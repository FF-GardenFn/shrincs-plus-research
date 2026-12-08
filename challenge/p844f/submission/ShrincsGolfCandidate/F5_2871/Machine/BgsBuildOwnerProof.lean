import ShrincsGolfCandidate.F5_2871.Machine.Base
import ShrincsGolfCandidate.F5_2871.Machine.CommonSub
import ShrincsGolfCandidate.F5_2871.Machine.BgsVerifyProof

/-!
# F5_2871 RV64IM `bgs_build_owner` Refinement Proof (`BgsBuildOwnerProof.lean`)

Proves exact query-for-query lockstep bisimulation between `SG_CODE_bgs_build_owner`
(`0x1a88#64`, 307 insns) and `bgsBuildOwnerIdeal`, establishing:
- `evalWithAnswerFn_bgsBuildOwnerIdeal`: computes `bgsSubtreeF h skSeed tIdx ri.val ow nextLeaf (rowDepth ri.val) 0`
  and, when `tap = true`, yields the exact tapped guard (`bgsSignRoundG4F.guard` / `bgsSignRoundG3F.guard`)
  and tapped sibling edge chains (`bgsSignRoundGL4F` / `bgsSignRoundG4F.edges` / `bgsSignRoundG3F.edges`).
- `qBlocks_bgsBuildOwnerIdeal` & `bgsBuildOwnerIdeal_bounded`: exact deterministic block count
  `bgsOwnerBlocks ri` (`289` for `ri = 0`, `381` for `ri = 5`, `223` for `ri = 11`, `177` otherwise)
  and `AllQueriesBounded`.
- `bgsBuildOwner_spec`: `SimRun signImage` refinement with stack-tree induction on `ADDR_OSTACK`,
  exact tapped writes into round `ri`'s disjoint `ADDR_NARR` slice when `tap = true`, and tight
  step/cycle/block bounds.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.BgsBuildOwnerProof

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

set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

abbrev SG_BO_BASE : Word := 0x1ab4#64
abbrev BS_SP_FRAME : Word := 0xfffb00#64
abbrev BO_SP_FRAME : Word := 0xfffa70#64

/-- Memory invariant for `skSeed` at `0x0000..0x0010` (`LAYOUT_SK`). -/
def SkSeedInMem (s : MachineState) (skSeed : Node) : Prop :=
  s.getMem 0#64 = skSeed.1 ∧ s.getMem 8#64 = skSeed.2

theorem SkSeedInMem.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {skSeed : Node} (h : SkSeedInMem s skSeed) (hm : MemEqOutside ranges s t)
    (hr : ∀ rng ∈ ranges, 16 ≤ rng.1) : SkSeedInMem t skSeed := by
  refine ⟨?_, ?_⟩
  · rw [hm 0#64 fun rng hrng => Or.inl (by have := hr rng hrng; simp; omega)]; exact h.1
  · rw [hm 8#64 fun rng hrng => Or.inl (by have := hr rng hrng; simp; omega)]; exact h.2

/-- Ping-pong BGS row buffer predicate (`ADDR_ROW_A = 0x4000` or `ADDR_ROW_B = 0x6000`). -/
def RowBufHolds (s : MachineState) (buf : Word) (n : Nat) (f : Nat → NodeC) : Prop :=
  ∀ i : Nat, i < n →
    s.getMem (buf + BitVec.ofNat 64 (32 * i)) = (f i).1 ∧
    s.getMem (buf + BitVec.ofNat 64 (32 * i + 8)) = (f i).2.1.zeroExtend 64 ∧
    s.getMem (buf + BitVec.ofNat 64 (32 * i + 16)) = quint64 (f i).2.2

theorem RowBufHolds.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {buf : Word} {n : Nat} {f : Nat → NodeC} (h : RowBufHolds s buf n f)
    (hm : MemEqOutside ranges s t) (hbound : buf.toNat + 32 * n < 2 ^ 64)
    (hr : ∀ rng ∈ ranges, rng.2 ≤ buf.toNat ∨ buf.toNat + 32 * n ≤ rng.1) :
    RowBufHolds t buf n f := fun i hi => by
  have hget : ∀ off : Nat, off < 24 → t.getMem (buf + BitVec.ofNat 64 (32 * i + off)) =
      s.getMem (buf + BitVec.ofNat 64 (32 * i + off)) := fun off hoff =>
    hm _ (fun rng hrng => by
      have ha : (buf + BitVec.ofNat 64 (32 * i + off)).toNat = buf.toNat + (32 * i + off) := by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [ha]; rcases hr rng hrng with h1 | h2 <;> omega)
  exact ⟨(hget 0 (by decide)).trans (h i hi).1, (hget 8 (by decide)).trans (h i hi).2.1,
    (hget 16 (by decide)).trans (h i hi).2.2⟩

/-- `ADDR_OSTACK[k]` (`0x1d00 + 32 * k`) holds a `NodeC`. -/
def OStackSlot (s : MachineState) (k : Nat) (n : NodeC) : Prop :=
  s.getMem (ADDR_OSTACK + BitVec.ofNat 64 (32 * k)) = n.1 ∧
  s.getMem (ADDR_OSTACK + BitVec.ofNat 64 (32 * k + 8)) = n.2.1.zeroExtend 64 ∧
  s.getMem (ADDR_OSTACK + BitVec.ofNat 64 (32 * k + 16)) = quint64 n.2.2

def bgsBuildOwnerClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

def bgsBuildOwnerMemRanges (ri : Fin 12) (tap : Bool) : List (Nat × Nat) :=
  let lo := if rowHasGuard ri.val then bgsEdgeBase ri - 1 else bgsEdgeBase ri
  let hi := bgsEdgeBase ri + rowDepth ri.val
  let base := [(0x1000, 0x1060), (ADDR_OSTACK.toNat, ADDR_OSTACK.toNat + 128),
               (BO_SP_FRAME.toNat, BS_SP_FRAME.toNat)]
  if tap then (ADDR_NARR.toNat + 32 * lo, ADDR_NARR.toNat + 32 * hi) :: base else base

/-! ### Section 1: Monadic Ideals (`chainTapIdealC`, `bgsBuildOwnerIdeal`) & Semantic/Block Proofs -/

def chainTapIdealC (w0Base tree : Word) (sh cap dig : Nat) (x : NodeC) (doTap : Bool) :
    OracleComp HashSpec (NodeC × NodeC) :=
  if doTap then
    chainIdealC w0Base tree sh 0 x (cap - dig) >>= fun mid =>
    chainIdealC w0Base tree sh (cap - dig) mid dig >>= fun top =>
    pure (top, mid)
  else
    chainIdealC w0Base tree sh 0 x cap >>= fun top =>
    pure (top, zeroNodeC)

private theorem chainIdealC_eval_add (h : Hash) (w0Base tree : Word) (sh start n m : Nat) (x : NodeC) :
    evalWithAnswerFn h (chainIdealC w0Base tree sh (start + n)
      (evalWithAnswerFn h (chainIdealC w0Base tree sh start x n)) m) =
    evalWithAnswerFn h (chainIdealC w0Base tree sh start x (n + m)) := by
  induction n generalizing start x with
  | zero => simp [chainIdealC]
  | succ k ih =>
    rw [show k + 1 + m = (k + m) + 1 by omega]
    simp only [chainIdealC, evalWithAnswerFn_bind, evalWithAnswerFn_qQuery]
    have h1 := ih (start + 1) (loNodeC (h (qBlock1 (w0Base ||| BitVec.ofNat 64 start <<< sh) tree x.1 (x.2.1.zeroExtend 64) 0#64 0#64 (quint64 x.2.2) 0#64)))
    simpa only [show start + (k + 1) = start + 1 + k by omega] using h1

theorem evalWithAnswerFn_chainTapIdealC_fst (h : Hash) (w0Base tree : Word) (sh cap dig : Nat)
    (hle : dig ≤ cap) (x : NodeC) (doTap : Bool) :
    (evalWithAnswerFn h (chainTapIdealC w0Base tree sh cap dig x doTap)).1 =
      evalWithAnswerFn h (chainIdealC w0Base tree sh 0 x cap) := by
  unfold chainTapIdealC
  cases doTap with
  | false => simp [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  | true =>
    simp only [↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have h1 := chainIdealC_eval_add h w0Base tree sh 0 (cap - dig) dig x
    simpa only [Nat.zero_add, show cap - dig + dig = cap by omega] using h1

theorem evalWithAnswerFn_chainTapIdealC_snd (h : Hash) (w0Base tree : Word) (sh cap dig : Nat)
    (x : NodeC) :
    (evalWithAnswerFn h (chainTapIdealC w0Base tree sh cap dig x true)).2 =
      evalWithAnswerFn h (chainIdealC w0Base tree sh 0 x (cap - dig)) := by
  simp [chainTapIdealC, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem chainTapIdealC_bounded (w0Base tree : Word) (sh cap dig : Nat) (x : NodeC) (doTap : Bool) :
    AllQueriesBounded (chainTapIdealC w0Base tree sh cap dig x doTap) := by
  unfold chainTapIdealC
  cases doTap with
  | false => exact allQueriesBounded_bind (chainIdealC_bounded _ _ _ _ _ _) fun _ => trivial
  | true =>
    exact allQueriesBounded_bind (chainIdealC_bounded _ _ _ _ _ _) fun _ =>
      allQueriesBounded_bind (chainIdealC_bounded _ _ _ _ _ _) fun _ => trivial

theorem qBlocks_chainIdealC (h : Hash) (w0Base tree : Word) (sh start steps : Nat) (x : NodeC) :
    qBlocks h (chainIdealC w0Base tree sh start x steps) = steps := by
  induction steps generalizing start x with
  | zero => rfl
  | succ k ih =>
    unfold chainIdealC
    rw [qBlocks_bind, qBlocks_qQuery, ih]; simp [qBlock1, Query.blocks]; omega

theorem qBlocks_chainTapIdealC (h : Hash) (w0Base tree : Word) (sh cap dig : Nat)
    (hle : dig ≤ cap) (x : NodeC) (doTap : Bool) :
    qBlocks h (chainTapIdealC w0Base tree sh cap dig x doTap) = cap := by
  unfold chainTapIdealC
  cases doTap with
  | false => simp [qBlocks_bind, qBlocks_chainIdealC]
  | true => simp [qBlocks_bind, qBlocks_chainIdealC]; omega

structure BgsOwnerRes where
  root  : NodeC
  guard : NodeC
  edges : Fin 4 → NodeC

def bgsOwnerLeafIdeal (skSeed : Node) (tIdx : Word) (ri : Fin 12) (ow : Nat)
    (nextLeaf : Nat → NodeC) (tap : Bool) (tapLf : Nat) (guardDig : Nat) (lf : Nat) :
    OracleComp HashSpec BgsOwnerRes :=
  (if rowHasGuard ri.val then
    qQuery (reqPrfBgs ri.val ow lf tIdx skSeed) >>= fun prfAns =>
    chainTapIdealC (w0BgsGuard ri.val ow lf 0) tIdx 24 (rowCap ri.val (rowDepth ri.val))
      guardDig (loNodeC prfAns) (tap && decide (lf = tapLf))
  else pure (zeroNodeC, zeroNodeC)) >>= fun gPair =>
  qQuery (reqBgsLeaf ri.val ow lf tIdx gPair.1 (nextLeaf lf)) >>= fun leafAns =>
  pure { root := loNodeC leafAns, guard := gPair.2, edges := fun _ => zeroNodeC }

def bgsOwnerSubtreeIdeal (skSeed : Node) (tIdx : Word) (ri : Fin 12) (ow : Nat)
    (nextLeaf : Nat → NodeC) (tap : Bool) (tapLf : Nat) (digs : Nat → Nat) :
    Nat → Nat → OracleComp HashSpec BgsOwnerRes
  | 0, p => bgsOwnerLeafIdeal skSeed tIdx ri ow nextLeaf tap tapLf (digs (rowDepth ri.val)) p
  | k + 1, p =>
    let d := rowDepth ri.val - 1 - k
    bgsOwnerSubtreeIdeal skSeed tIdx ri ow nextLeaf tap tapLf digs k (2 * p) >>= fun resL =>
    chainTapIdealC (w0BgsEdge ri.val ow d (2 * p) 0) tIdx 28 (rowCap ri.val d) (digs d)
      resL.root (tap && decide (2 * p = (tapLf / 2 ^ k) ^^^ 1)) >>= fun eL =>
    bgsOwnerSubtreeIdeal skSeed tIdx ri ow nextLeaf tap tapLf digs k (2 * p + 1) >>= fun resR =>
    chainTapIdealC (w0BgsEdge ri.val ow d (2 * p + 1) 0) tIdx 28 (rowCap ri.val d) (digs d)
      resR.root (tap && decide (2 * p + 1 = (tapLf / 2 ^ k) ^^^ 1)) >>= fun eR =>
    qQuery (reqBgsMerge ri.val ow d p tIdx eL.1 eR.1) >>= fun mAns =>
    pure {
      root := loNodeC mAns,
      guard := if tapLf < (2 * p + 1) * 2 ^ k then resL.guard else resR.guard,
      edges := fun j =>
        if j.val = d then
          if (tapLf / 2 ^ k) ^^^ 1 = 2 * p then eL.2 else eR.2
        else if tapLf < (2 * p + 1) * 2 ^ k then resL.edges j else resR.edges j
    }

def bgsBuildOwnerIdeal (skSeed : Node) (tIdx : Word) (ri : Fin 12) (ow : Nat)
    (nextLeaf : Nat → NodeC) (tap : Bool) (tapLf : Nat) (digs : Nat → Nat) :
    OracleComp HashSpec BgsOwnerRes :=
  bgsOwnerSubtreeIdeal skSeed tIdx ri ow nextLeaf tap tapLf digs (rowDepth ri.val) 0

theorem bgsBuildOwnerIdeal_eq (skSeed : Node) (tIdx : Word) (ri : Fin 12) (ow : Nat)
    (nextLeaf : Nat → NodeC) (tap : Bool) (tapLf : Nat) (digs : Nat → Nat) :
    bgsBuildOwnerIdeal skSeed tIdx ri ow nextLeaf tap tapLf digs =
      bgsOwnerSubtreeIdeal skSeed tIdx ri ow nextLeaf tap tapLf digs (rowDepth ri.val) 0 := rfl

/-- Exact per-subtree hash block count of `bgsOwnerSubtreeIdeal`. -/
def bgsSubBlocks (ri : Fin 12) : Nat → Nat
  | 0 => (if rowHasGuard ri.val then 1 + rowCap ri.val (rowDepth ri.val) else 0) + 1
  | k + 1 => 2 * bgsSubBlocks ri k + 2 * rowCap ri.val (rowDepth ri.val - 1 - k) + 1

def bgsOwnerBlocks (ri : Fin 12) : Nat := bgsSubBlocks ri (rowDepth ri.val)

theorem bgsOwnerBlocks_val (ri : Fin 12) :
    bgsOwnerBlocks ri =
      if ri.val = 0 then 303 else if ri.val = 5 then 345 else if ri.val = 11 then 261 else 205 := by
  fin_cases ri <;> decide

private theorem rowCap_le_16 (ri : Fin 12) (j : Nat) : rowCap ri.val j ≤ 16 := by
  fin_cases ri <;>
    (rcases j with _ | _ | _ | _ | _ | j <;> simp [rowCap, capList0, capListGL, capListG, capListL])

private theorem shapeCapByte_eq_rowCap (ri : Fin 12) (j : Fin 5)
    (hj : j.val < if rowHasGuard ri.val then rowDepth ri.val + 1 else rowDepth ri.val) :
    shapeCapByte (bgsShape ri) j = rowCap ri.val j.val := by
  fin_cases ri <;> fin_cases j <;> simp [shapeCapByte, bgsShape, rowCap, rowHasGuard, rowDepth,
    r0Caps, rglCaps, rgCaps, rlCaps, capList0, capListGL, capListG, capListL] at hj ⊢

theorem bgsRoundDig_le_cap (d : HMsgDecoded) (ri : Fin 12) (j : Nat)
    (hj : j < if rowHasGuard ri.val then rowDepth ri.val + 1 else rowDepth ri.val) :
    bgsRoundDig d ri j ≤ rowCap ri.val j := by
  have h0 : ∀ jf : Fin 4, r0Digit d.rk0 jf ≤ capList0 jf.val := fun jf => by
    have h := r0Digit_le d.rk0 jf; fin_cases jf <;> exact h
  have hgl : ∀ (i : Fin 9) (jf : Fin 4), rglDigit (d.rkGL i) jf ≤ capListGL jf.val := fun i jf => by
    have h := rglDigit_le (d.rkGL i) jf; fin_cases jf <;> exact h
  have hg : ∀ jf : Fin 5, rgDigit d.rkG5 jf ≤ capListG jf.val := fun jf => by
    have h := rgDigit_le d.rkG5 jf; fin_cases jf <;> exact h
  have hl : ∀ jf : Fin 4, rlDigit d.rkL jf ≤ capListL jf.val := fun jf => by
    have h := rlDigit_le d.rkL jf; fin_cases jf <;> exact h
  by_cases hr0 : ri.val = 0
  · have heq : ri = ⟨0, by decide⟩ := Fin.ext hr0; subst heq
    have hj4 : j < 4 := by simpa [rowHasGuard, rowDepth] using hj
    have hd : bgsRoundDig d ⟨0, by decide⟩ j = r0Digit d.rk0 ⟨j, hj4⟩ := by unfold bgsRoundDig; rw [dif_pos rfl, dif_pos hj4]
    rw [hd]; simpa [rowCap] using h0 ⟨j, hj4⟩
  · by_cases hr5 : ri.val = 5
    · have heq : ri = ⟨5, by decide⟩ := Fin.ext hr5; subst heq
      have hj5 : j < 5 := by simpa [rowHasGuard, rowDepth] using hj
      have hd : bgsRoundDig d ⟨5, by decide⟩ j = rgDigit d.rkG5 ⟨j, hj5⟩ := by
        unfold bgsRoundDig; rw [dif_neg (by decide : (5 : Nat) ≠ 0), dif_pos rfl, dif_pos hj5]
      rw [hd]; simpa [rowCap] using hg ⟨j, hj5⟩
    · by_cases hr11 : ri.val = 11
      · have heq : ri = ⟨11, by decide⟩ := Fin.ext hr11; subst heq
        have hj4 : j < 4 := by simpa [rowHasGuard, rowDepth] using hj
        have hd : bgsRoundDig d ⟨11, by decide⟩ j = rlDigit d.rkL ⟨j, hj4⟩ := by
          unfold bgsRoundDig; rw [dif_neg (by decide : (11 : Nat) ≠ 0), dif_neg (by decide : (11 : Nat) ≠ 5), dif_pos rfl, dif_pos hj4]
        rw [hd]; simpa [rowCap] using hl ⟨j, hj4⟩
      · have hj4 : j < 4 := by simp [rowHasGuard, rowDepth, hr5, hr11] at hj; exact hj
        have hd : bgsRoundDig d ri j = rglDigit (d.rkGL ⟨glRankIdx ri.val, by unfold glRankIdx; have := ri.isLt; split <;> omega⟩) ⟨j, hj4⟩ := by
          unfold bgsRoundDig; rw [dif_neg hr0, dif_neg hr5, dif_neg hr11, dif_pos hj4]
        rw [hd]; simpa [rowCap, hr0, hr5, hr11] using hgl _ ⟨j, hj4⟩

theorem bgsRoundLf_lt_pow (d : HMsgDecoded) (ri : Fin 12) :
    bgsRoundLf d ri < 2 ^ rowDepth ri.val := by
  unfold bgsRoundLf rowDepth
  split <;> rename_i h
  · have h11 : ri.val ≠ 11 := by omega
    rw [if_neg h11]; exact (d.edges11 ⟨ri.val, h⟩).isLt
  · have h11 : ri.val = 11 := by have := ri.isLt; omega
    rw [if_pos h11]; exact d.edge11.isLt

theorem evalWithAnswerFn_bgsOwnerSubtree_root (h : Hash) (skSeed : Node) (tIdx : Word)
    (ri : Fin 12) (ow : Nat) (nextLeaf : Nat → NodeC) (tap : Bool) (tapLf : Nat)
    (digs : Nat → Nat)
    (hdig : ∀ j, j < (if rowHasGuard ri.val then rowDepth ri.val + 1 else rowDepth ri.val) → digs j ≤ rowCap ri.val j) :
    ∀ (k p : Nat), k ≤ rowDepth ri.val →
      (evalWithAnswerFn h (bgsOwnerSubtreeIdeal skSeed tIdx ri ow nextLeaf tap tapLf digs k p)).root =
        bgsSubtreeF h skSeed tIdx ri.val ow nextLeaf k p := by
  intro k
  induction k with
  | zero =>
    intro p _
    unfold bgsOwnerSubtreeIdeal bgsOwnerLeafIdeal bgsSubtreeF
    dsimp only
    cases hrg : rowHasGuard ri.val with
    | false => simp [evalWithAnswerFn_bind, evalWithAnswerFn_qQuery, evalWithAnswerFn_pure]
    | true =>
      have hcap := rowCap_le_16 ri (rowDepth ri.val)
      have hdle := hdig (rowDepth ri.val) (by simp [hrg])
      simp only [↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_qQuery, evalWithAnswerFn_pure]
      rw [evalWithAnswerFn_chainTapIdealC_fst h _ _ _ _ _ hdle,
        evalWithAnswerFn_chainIdealC_bgsGuard h ri.val ow p tIdx 0 _ (by omega)]
      simp
  | succ k ih =>
    intro p hk
    unfold bgsOwnerSubtreeIdeal
    dsimp only
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_qQuery, evalWithAnswerFn_pure]
    have hd_lt : rowDepth ri.val - 1 - k < rowDepth ri.val := by omega
    have hd_lt' : rowDepth ri.val - 1 - k < (if rowHasGuard ri.val then rowDepth ri.val + 1 else rowDepth ri.val) := by
      split <;> omega
    have hcap := rowCap_le_16 ri (rowDepth ri.val - 1 - k)
    have hdle := hdig _ hd_lt'
    rw [evalWithAnswerFn_chainTapIdealC_fst h _ _ _ _ _ hdle,
      evalWithAnswerFn_chainTapIdealC_fst h _ _ _ _ _ hdle,
      ih (2 * p) (by omega), ih (2 * p + 1) (by omega),
      evalWithAnswerFn_chainIdealC_bgsEdge h ri.val ow _ (2 * p) tIdx 0 _ (by omega),
      evalWithAnswerFn_chainIdealC_bgsEdge h ri.val ow _ (2 * p + 1) tIdx 0 _ (by omega)]
    have hdeq : rowDepth ri.val - 1 - k = rowDepth ri.val - (k + 1) := by omega
    rw [hdeq]; rfl

theorem evalWithAnswerFn_bgsOwnerSubtree_guard (h : Hash) (skSeed : Node) (tIdx : Word)
    (ri : Fin 12) (ow : Nat) (nextLeaf : Nat → NodeC) (tapLf : Nat) (digs : Nat → Nat)
    (hrg : rowHasGuard ri.val = true)
    (_hdig : ∀ j, j < rowDepth ri.val + 1 → digs j ≤ rowCap ri.val j) :
    ∀ (k p : Nat), k ≤ rowDepth ri.val → p * 2 ^ k ≤ tapLf → tapLf < (p + 1) * 2 ^ k →
      (evalWithAnswerFn h (bgsOwnerSubtreeIdeal skSeed tIdx ri ow nextLeaf true tapLf digs k p)).guard =
        bgsGuardChainF h ri.val ow tapLf tIdx 0 (loNodeC (h (reqPrfBgs ri.val ow tapLf tIdx skSeed)))
          (rowCap ri.val (rowDepth ri.val) - digs (rowDepth ri.val)) := by
  intro k
  induction k with
  | zero =>
    intro p _ hlo hhi
    have hp : p = tapLf := by simp at hlo hhi; omega
    subst hp
    unfold bgsOwnerSubtreeIdeal bgsOwnerLeafIdeal
    simp only [hrg, ↓reduceIte, Bool.true_and, decide_true, evalWithAnswerFn_bind, evalWithAnswerFn_qQuery, evalWithAnswerFn_pure]
    rw [evalWithAnswerFn_chainTapIdealC_snd]
    have hcap := rowCap_le_16 ri (rowDepth ri.val)
    exact evalWithAnswerFn_chainIdealC_bgsGuard h ri.val ow p tIdx 0 _ (by omega) _
  | succ k ih =>
    intro p hk hlo hhi
    unfold bgsOwnerSubtreeIdeal
    dsimp only
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_qQuery, evalWithAnswerFn_pure]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    by_cases hlt : tapLf < (2 * p + 1) * 2 ^ k
    · rw [if_pos hlt]
      exact ih (2 * p) (by omega) (by rw [hpow] at hlo; nlinarith) hlt
    · rw [if_neg hlt]
      exact ih (2 * p + 1) (by omega) (by omega) (by rw [hpow] at hhi; nlinarith)

private theorem nat_two_mul_xor_one (k : Nat) : (2 * k) ^^^ 1 = 2 * k + 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ m =>
    have h1 : Nat.testBit 1 (m + 1) = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have : 2 ≤ 2 ^ (m + 1) := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_pos m)
      simp [Nat.div_eq_of_lt (by omega : 1 < 2 ^ (m + 1))]
    have heq : (2 * k + 1) / 2 ^ (m + 1) = (2 * k) / 2 ^ (m + 1) := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]; congr 1; omega
    rw [h1, Bool.xor_false]; simp [Nat.testBit, Nat.shiftRight_eq_div_pow, heq]

private theorem nat_div_xor1_eq (tapLf k p : Nat) (hlo : p * 2 ^ (k + 1) ≤ tapLf)
    (hhi : tapLf < (p + 1) * 2 ^ (k + 1)) :
    (tapLf < (2 * p + 1) * 2 ^ k → (tapLf / 2 ^ k) ^^^ 1 = 2 * p + 1) ∧
    (¬ tapLf < (2 * p + 1) * 2 ^ k → (tapLf / 2 ^ k) ^^^ 1 = 2 * p) := by
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  constructor
  · intro hlt
    have hq : tapLf / 2 ^ k = 2 * p := by
      have h1 : (2 * p) * 2 ^ k ≤ tapLf := by rw [hpow] at hlo; nlinarith
      exact Nat.div_eq_of_lt_le h1 hlt
    rw [hq]; exact nat_two_mul_xor_one p
  · intro hge
    have hq : tapLf / 2 ^ k = 2 * p + 1 := by
      have h2 : tapLf < (2 * p + 2) * 2 ^ k := by rw [hpow] at hhi; nlinarith
      exact Nat.div_eq_of_lt_le (by omega) h2
    rw [hq, ← nat_two_mul_xor_one p, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem evalWithAnswerFn_bgsOwnerSubtree_edges (h : Hash) (skSeed : Node) (tIdx : Word)
    (ri : Fin 12) (ow : Nat) (nextLeaf : Nat → NodeC) (tapLf : Nat) (digs : Nat → Nat)
    (hdig : ∀ j, j < (if rowHasGuard ri.val then rowDepth ri.val + 1 else rowDepth ri.val) → digs j ≤ rowCap ri.val j) :
    ∀ (k p : Nat), k ≤ rowDepth ri.val → p * 2 ^ k ≤ tapLf → tapLf < (p + 1) * 2 ^ k →
      ∀ (j : Fin 4), rowDepth ri.val - k ≤ j.val → j.val < rowDepth ri.val →
        let k' := rowDepth ri.val - 1 - j.val
        let sibIdx := (tapLf / 2 ^ k') ^^^ 1
        (evalWithAnswerFn h (bgsOwnerSubtreeIdeal skSeed tIdx ri ow nextLeaf true tapLf digs k p)).edges j =
          bgsEdgeChainF h ri.val ow j.val sibIdx tIdx 0
            (bgsSubtreeF h skSeed tIdx ri.val ow nextLeaf k' sibIdx) (rowCap ri.val j.val - digs j.val) := by
  intro k
  induction k with
  | zero => intro p _ _ _ j hj1 hj2; omega
  | succ k ih =>
    intro p hk hlo hhi j hj1 hj2
    unfold bgsOwnerSubtreeIdeal
    dsimp only
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_qQuery, evalWithAnswerFn_pure]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    obtain ⟨hxL, hxR⟩ := nat_div_xor1_eq tapLf k p hlo hhi
    by_cases hjd : j.val = rowDepth ri.val - 1 - k
    · rw [if_pos hjd]
      have hk' : rowDepth ri.val - 1 - j.val = k := by omega
      have hcap := rowCap_le_16 ri (rowDepth ri.val - 1 - k)
      by_cases hlt : tapLf < (2 * p + 1) * 2 ^ k
      · have hsib := hxL hlt
        rw [if_neg (by omega : ¬ (tapLf / 2 ^ k) ^^^ 1 = 2 * p)]
        simp only [Bool.true_and, hsib, decide_true]
        rw [evalWithAnswerFn_chainTapIdealC_snd,
          evalWithAnswerFn_bgsOwnerSubtree_root h skSeed tIdx ri ow nextLeaf true tapLf digs hdig k (2 * p + 1) (by omega),
          evalWithAnswerFn_chainIdealC_bgsEdge h ri.val ow _ (2 * p + 1) tIdx 0 _ (by omega)]
        rw [hk', hsib, hjd]
      · have hsib := hxR hlt
        rw [if_pos hsib]
        simp only [Bool.true_and, hsib, decide_true]
        rw [evalWithAnswerFn_chainTapIdealC_snd,
          evalWithAnswerFn_bgsOwnerSubtree_root h skSeed tIdx ri ow nextLeaf true tapLf digs hdig k (2 * p) (by omega),
          evalWithAnswerFn_chainIdealC_bgsEdge h ri.val ow _ (2 * p) tIdx 0 _ (by omega)]
        rw [hk', hsib, hjd]
    · rw [if_neg hjd]
      have hj1' : rowDepth ri.val - k ≤ j.val := by omega
      by_cases hlt : tapLf < (2 * p + 1) * 2 ^ k
      · rw [if_pos hlt]
        exact ih (2 * p) (by omega) (by rw [hpow] at hlo; nlinarith) hlt j hj1' hj2
      · rw [if_neg hlt]
        exact ih (2 * p + 1) (by omega) (by omega) (by rw [hpow] at hhi; nlinarith) j hj1' hj2

theorem qBlocks_bgsOwnerSubtreeIdeal (h : Hash) (skSeed : Node) (tIdx : Word)
    (ri : Fin 12) (ow : Nat) (nextLeaf : Nat → NodeC) (tap : Bool) (tapLf : Nat) (digs : Nat → Nat)
    (hdig : ∀ j, j < (if rowHasGuard ri.val then rowDepth ri.val + 1 else rowDepth ri.val) → digs j ≤ rowCap ri.val j) :
    ∀ (k p : Nat), k ≤ rowDepth ri.val →
      qBlocks h (bgsOwnerSubtreeIdeal skSeed tIdx ri ow nextLeaf tap tapLf digs k p) = bgsSubBlocks ri k := by
  intro k
  induction k with
  | zero =>
    intro p _
    unfold bgsOwnerSubtreeIdeal bgsOwnerLeafIdeal bgsSubBlocks
    cases hrg : rowHasGuard ri.val with
    | false => simp [qBlocks_bind, reqBgsLeaf, qBlock1, Query.blocks]
    | true =>
      have hdle := hdig (rowDepth ri.val) (by simp [hrg])
      simp [qBlocks_bind, qBlocks_chainTapIdealC h _ _ _ _ _ hdle, reqPrfBgs, reqBgsLeaf, qBlock1, Query.blocks]; omega
  | succ k ih =>
    intro p hk
    unfold bgsOwnerSubtreeIdeal bgsSubBlocks
    dsimp only
    have hdle := hdig (rowDepth ri.val - 1 - k) (by split <;> omega)
    simp only [qBlocks_bind, qBlocks_qQuery, qBlocks_pure, ih (2 * p) (by omega), ih (2 * p + 1) (by omega),
      qBlocks_chainTapIdealC h _ _ _ _ _ hdle, reqBgsMerge, qBlock1, Query.blocks]
    omega

theorem bgsOwnerSubtreeIdeal_bounded (skSeed : Node) (tIdx : Word) (ri : Fin 12) (ow : Nat)
    (nextLeaf : Nat → NodeC) (tap : Bool) (tapLf : Nat) (digs : Nat → Nat) :
    ∀ k p, AllQueriesBounded (bgsOwnerSubtreeIdeal skSeed tIdx ri ow nextLeaf tap tapLf digs k p) := by
  intro k
  induction k with
  | zero =>
    intro p
    unfold bgsOwnerSubtreeIdeal bgsOwnerLeafIdeal
    refine allQueriesBounded_bind ?_ fun _ =>
      allQueriesBounded_bind ⟨show (0 : Nat) < 6 by decide, fun _ => trivial⟩ fun _ => trivial
    cases rowHasGuard ri.val with
    | false => exact trivial
    | true =>
      exact allQueriesBounded_bind ⟨show (0 : Nat) < 6 by decide, fun _ => trivial⟩ fun _ =>
        chainTapIdealC_bounded _ _ _ _ _ _ _
  | succ k ih =>
    intro p
    unfold bgsOwnerSubtreeIdeal
    dsimp only
    exact allQueriesBounded_bind (ih (2 * p)) fun _ =>
      allQueriesBounded_bind (chainTapIdealC_bounded _ _ _ _ _ _ _) fun _ =>
        allQueriesBounded_bind (ih (2 * p + 1)) fun _ =>
          allQueriesBounded_bind (chainTapIdealC_bounded _ _ _ _ _ _ _) fun _ =>
            allQueriesBounded_bind ⟨show (0 : Nat) < 6 by decide, fun _ => trivial⟩ fun _ => trivial

theorem bgsBuildOwnerIdeal_bounded (skSeed : Node) (tIdx : Word) (ri : Fin 12) (ow : Nat)
    (nextLeaf : Nat → NodeC) (tap : Bool) (tapLf : Nat) (digs : Nat → Nat) :
    AllQueriesBounded (bgsBuildOwnerIdeal skSeed tIdx ri ow nextLeaf tap tapLf digs) :=
  bgsOwnerSubtreeIdeal_bounded skSeed tIdx ri ow nextLeaf tap tapLf digs (rowDepth ri.val) 0

attribute [irreducible] bgsBuildOwnerIdeal

/-! ### Section 2: `SG_CODE_bgs_build_owner` Symbolic Basic Blocks & Helper Lemmas -/

private theorem boSub (off len : Nat) (blk : List (BitVec 32))
    (hblk : blk = (SG_CODE_bgs_build_owner.drop off).take len)
    (hlen : off + len ≤ SG_CODE_bgs_build_owner.length) :
    CodeAt signImage (SG_BO_BASE + BitVec.ofNat 64 (4 * off)) blk := by
  rw [hblk]; exact CodeAt.sub codeAt_SG_bgs_build_owner off len hlen

private def boBlkProl1 : List (BitVec 32) := SG_CODE_bgs_build_owner.take 14
private def boBlkProl2 : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 14).take 11
private def boBlkMeta0 : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 25).take 3
private def boBlkChk5 : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 28).take 2
private def boBlkMeta5 : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 30).take 4
private def boBlkChk11 : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 34).take 2
private def boBlkMeta11 : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 36).take 5
private def boBlkMetaGL : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 41).take 3
private def boBlkMetaGL1 : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 44).take 1
private def boBlkMD1 : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 45).take 2
private def boBlkMD2 : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 47).take 10

private def boBlkChkG : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 57).take 2
private def boBlkPrfPre : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 59).take 22
private def boBlkGCapAddr : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 83).take 5
private def boBlkGPrep : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 89).take 10
private def boBlkGChkLf : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 99).take 2
private def boBlkGTap1 : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 101).take 9
private def boBlkGTapSt : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 111).take 13
private def boBlkGTap2 : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 125).take 11
private def boBlkGTapJmp : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 137).take 1
private def boBlkGFull : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 138).take 1
private def boBlkGFullJmp : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 140).take 1
private def boBlkNoG : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 141).take 3

private def boBlkLeafPre : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 144).take 5
private def boBlkChildLd : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 149).take 9
private def boBlkChildZ : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 158).take 3
private def boBlkLeafH : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 161).take 7
private def boBlkLeafPost : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 170).take 4

private def boBlkECapAddr : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 174).take 8
private def boBlkEPrep : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 183).take 15
private def boBlkEChkSib : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 198).take 4
private def boBlkETap1 : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 202).take 9
private def boBlkETapSt : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 212).take 15
private def boBlkETap2 : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 228).take 11
private def boBlkETapJmp : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 240).take 1
private def boBlkEFull : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 241).take 1
private def boBlkEPost : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 243).take 6
private def boBlkPush : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 249).take 8
private def boBlkMergePre : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 257).take 22
private def boBlkMergePost : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 281).take 5
private def boBlkLfNext : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 286).take 3
private def boBlkEp : List (BitVec 32) := (SG_CODE_bgs_build_owner.drop 289).take 17

shrincs_block boSymProl1 := symRun {} boBlkProl1 0x1000#64 16
shrincs_block boSymProl2 := symRun {} boBlkProl2 0x1000#64 14
shrincs_block boSymMeta0 := symRun {} boBlkMeta0 0x1000#64 6
shrincs_block boSymChk5 := symRun {} boBlkChk5 0x1000#64 4
shrincs_block boSymMeta5 := symRun {} boBlkMeta5 0x1000#64 6
shrincs_block boSymChk11 := symRun {} boBlkChk11 0x1000#64 4
shrincs_block boSymMeta11 := symRun {} boBlkMeta11 0x1000#64 8
shrincs_block boSymMetaGL := symRun {} boBlkMetaGL 0x1000#64 6
shrincs_block boSymMetaGL1 := symRun {} boBlkMetaGL1 0x1000#64 4
shrincs_block boSymMD1 := symRun {} boBlkMD1 0x1000#64 4
shrincs_block boSymMD2 := symRun {} boBlkMD2 0x1000#64 14

shrincs_block boSymChkG := symRun {} boBlkChkG 0x1000#64 4
shrincs_block boSymPrfPre := symRun {} boBlkPrfPre 0x1000#64 26
shrincs_block boSymGCapAddr := symRun {} boBlkGCapAddr 0x1000#64 8
shrincs_block boSymGPrep := symRun {} boBlkGPrep 0x1000#64 14
shrincs_block boSymGChkLf := symRun {} boBlkGChkLf 0x1000#64 4
shrincs_block boSymGTap1 := symRun {} boBlkGTap1 0x1000#64 12
shrincs_block boSymGTapSt := symRun {} boBlkGTapSt 0x1000#64 16
shrincs_block boSymGTap2 := symRun {} boBlkGTap2 0x1000#64 14
shrincs_block boSymGTapJmp := symRun {} boBlkGTapJmp 0x1000#64 4
shrincs_block boSymGFull := symRun {} boBlkGFull 0x1000#64 4
shrincs_block boSymGFullJmp := symRun {} boBlkGFullJmp 0x1000#64 4
shrincs_block boSymNoG := symRun {} boBlkNoG 0x1000#64 6

shrincs_block boSymLeafPre := symRun {} boBlkLeafPre 0x1000#64 8
shrincs_block boSymChildLd := symRun {} boBlkChildLd 0x1000#64 12
shrincs_block boSymChildZ := symRun {} boBlkChildZ 0x1000#64 6
shrincs_block boSymLeafH := symRun {} boBlkLeafH 0x1000#64 10
shrincs_block boSymLeafPost := symRun {} boBlkLeafPost 0x1000#64 8

shrincs_block boSymECapAddr := symRun {} boBlkECapAddr 0x1000#64 12
shrincs_block boSymEPrep := symRun {} boBlkEPrep 0x1000#64 20
shrincs_block boSymEChkSib := symRun {} boBlkEChkSib 0x1000#64 8
shrincs_block boSymETap1 := symRun {} boBlkETap1 0x1000#64 12
shrincs_block boSymETapSt := symRun {} boBlkETapSt 0x1000#64 20
shrincs_block boSymETap2 := symRun {} boBlkETap2 0x1000#64 14
shrincs_block boSymETapJmp := symRun {} boBlkETapJmp 0x1000#64 4
shrincs_block boSymEFull := symRun {} boBlkEFull 0x1000#64 4
shrincs_block boSymEPost := symRun {} boBlkEPost 0x1000#64 10
shrincs_block boSymPush := symRun {} boBlkPush 0x1000#64 12
shrincs_block boSymMergePre := symRun {} boBlkMergePre 0x1000#64 26
shrincs_block boSymMergePost := symRun {} boBlkMergePost 0x1000#64 8
shrincs_block boSymLfNext := symRun {} boBlkLfNext 0x1000#64 6
shrincs_block boSymEp := symRun {} boBlkEp 0x1000#64 20

private theorem boIndepProl1 : allPcIndep boBlkProl1 = true := rfl
private theorem boIndepProl2 : allPcIndep boBlkProl2 = true := rfl
private theorem boIndepMeta0 : allPcIndep boBlkMeta0 = true := rfl
private theorem boIndepChk5 : allPcIndep boBlkChk5 = true := rfl
private theorem boIndepMeta5 : allPcIndep boBlkMeta5 = true := rfl
private theorem boIndepChk11 : allPcIndep boBlkChk11 = true := rfl
private theorem boIndepMeta11 : allPcIndep boBlkMeta11 = true := rfl
private theorem boIndepMetaGL : allPcIndep boBlkMetaGL = true := rfl
private theorem boIndepMetaGL1 : allPcIndep boBlkMetaGL1 = true := rfl
private theorem boIndepMD1 : allPcIndep boBlkMD1 = true := rfl
private theorem boIndepMD2 : allPcIndep boBlkMD2 = true := rfl
private theorem boIndepChkG : allPcIndep boBlkChkG = true := rfl
private theorem boIndepPrfPre : allPcIndep boBlkPrfPre = true := rfl
private theorem boIndepGCapAddr : allPcIndep boBlkGCapAddr = true := rfl
private theorem boIndepGPrep : allPcIndep boBlkGPrep = true := rfl
private theorem boIndepGChkLf : allPcIndep boBlkGChkLf = true := rfl
private theorem boIndepGTap1 : allPcIndep boBlkGTap1 = true := rfl
private theorem boIndepGTapSt : allPcIndep boBlkGTapSt = true := rfl
private theorem boIndepGTap2 : allPcIndep boBlkGTap2 = true := rfl
private theorem boIndepGTapJmp : allPcIndep boBlkGTapJmp = true := rfl
private theorem boIndepGFull : allPcIndep boBlkGFull = true := rfl
private theorem boIndepGFullJmp : allPcIndep boBlkGFullJmp = true := rfl
private theorem boIndepNoG : allPcIndep boBlkNoG = true := rfl
private theorem boIndepLeafPre : allPcIndep boBlkLeafPre = true := rfl
private theorem boIndepChildLd : allPcIndep boBlkChildLd = true := rfl
private theorem boIndepChildZ : allPcIndep boBlkChildZ = true := rfl
private theorem boIndepLeafH : allPcIndep boBlkLeafH = true := rfl
private theorem boIndepLeafPost : allPcIndep boBlkLeafPost = true := rfl
private theorem boIndepECapAddr : allPcIndep boBlkECapAddr = true := rfl
private theorem boIndepEPrep : allPcIndep boBlkEPrep = true := rfl
private theorem boIndepEChkSib : allPcIndep boBlkEChkSib = true := rfl
private theorem boIndepETap1 : allPcIndep boBlkETap1 = true := rfl
private theorem boIndepETapSt : allPcIndep boBlkETapSt = true := rfl
private theorem boIndepETap2 : allPcIndep boBlkETap2 = true := rfl
private theorem boIndepETapJmp : allPcIndep boBlkETapJmp = true := rfl
private theorem boIndepEFull : allPcIndep boBlkEFull = true := rfl
private theorem boIndepEPost : allPcIndep boBlkEPost = true := rfl
private theorem boIndepPush : allPcIndep boBlkPush = true := rfl
private theorem boIndepMergePre : allPcIndep boBlkMergePre = true := rfl
private theorem boIndepMergePost : allPcIndep boBlkMergePost = true := rfl
private theorem boIndepLfNext : allPcIndep boBlkLfNext = true := rfl
private theorem boIndepEp : allPcIndep boBlkEp = true := rfl

private theorem boMemNilProl2 : boSymProl2.res.st.mem = [] := rfl
private theorem boMemNilMeta0 : boSymMeta0.res.st.mem = [] := rfl
private theorem boMemNilChk5 : boSymChk5.res.st.mem = [] := rfl
private theorem boMemNilMeta5 : boSymMeta5.res.st.mem = [] := rfl
private theorem boMemNilChk11 : boSymChk11.res.st.mem = [] := rfl
private theorem boMemNilMeta11 : boSymMeta11.res.st.mem = [] := rfl
private theorem boMemNilMetaGL : boSymMetaGL.res.st.mem = [] := rfl
private theorem boMemNilMetaGL1 : boSymMetaGL1.res.st.mem = [] := rfl
private theorem boMemNilChkG : boSymChkG.res.st.mem = [] := rfl
private theorem boMemNilGCapAddr : boSymGCapAddr.res.st.mem = [] := rfl
private theorem boMemNilGPrep : boSymGPrep.res.st.mem = [] := rfl
private theorem boMemNilGChkLf : boSymGChkLf.res.st.mem = [] := rfl
private theorem boMemNilGTap2 : boSymGTap2.res.st.mem = [] := rfl
private theorem boMemNilGTapJmp : boSymGTapJmp.res.st.mem = [] := rfl
private theorem boMemNilGFull : boSymGFull.res.st.mem = [] := rfl
private theorem boMemNilGFullJmp : boSymGFullJmp.res.st.mem = [] := rfl
private theorem boMemNilNoG : boSymNoG.res.st.mem = [] := rfl
private theorem boMemNilLeafPre : boSymLeafPre.res.st.mem = [] := rfl
private theorem boMemNilChildLd : boSymChildLd.res.st.mem = [] := rfl
private theorem boMemNilChildZ : boSymChildZ.res.st.mem = [] := rfl
private theorem boMemNilLeafH : boSymLeafH.res.st.mem = [] := rfl
private theorem boMemNilLeafPost : boSymLeafPost.res.st.mem = [] := rfl
private theorem boMemNilECapAddr : boSymECapAddr.res.st.mem = [] := rfl
private theorem boMemNilEPrep : boSymEPrep.res.st.mem = [] := rfl
private theorem boMemNilEChkSib : boSymEChkSib.res.st.mem = [] := rfl
private theorem boMemNilETap2 : boSymETap2.res.st.mem = [] := rfl
private theorem boMemNilETapJmp : boSymETapJmp.res.st.mem = [] := rfl
private theorem boMemNilEFull : boSymEFull.res.st.mem = [] := rfl
private theorem boMemNilEPost : boSymEPost.res.st.mem = [] := rfl
private theorem boMemNilMergePre : boSymMergePre.res.st.mem = [] := rfl
private theorem boMemNilMergePost : boSymMergePost.res.st.mem = [] := rfl
private theorem boMemNilLfNext : boSymLfNext.res.st.mem = [] := rfl
private theorem boMemNilEp : boSymEp.res.st.mem = [] := rfl

private theorem SimRun.bind_flat {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl (by rintro u b c ⟨_, _, _, _, _, _, hq, _, rfl⟩ _; exact hq)

private theorem w0PrfBgs_rv64 (ri : Fin 12) (ow lf : Nat) (how : ow < 256) (hlf : lf < 16) :
    (((BitVec.ofNat 64 ri.val <<< 8) ||| 1#64) ||| (BitVec.ofNat 64 ow <<< 12)) ||| (BitVec.ofNat 64 lf <<< 20) =
      w0PrfBgs ri.val ow lf := by
  have hri := ri.isLt
  have h1 : (BitVec.ofNat 64 ri.val <<< 8) ||| 1#64 = BitVec.ofNat 64 (1 + 2 ^ 8 * ri.val) := by
    rw [BitVec.or_comm, bv_or_shift_eq_add (by decide : 1 < 2 ^ 8) (by decide) (by omega)]; congr 1; omega
  have h2 : BitVec.ofNat 64 (1 + 2 ^ 8 * ri.val) ||| (BitVec.ofNat 64 ow <<< 12) =
      BitVec.ofNat 64 (1 + 2 ^ 8 * ri.val + 2 ^ 12 * ow) := by
    rw [bv_or_shift_eq_add (by omega : 1 + 2 ^ 8 * ri.val < 2 ^ 12) (by decide) (by omega)]; congr 1; omega
  have h3 : BitVec.ofNat 64 (1 + 2 ^ 8 * ri.val + 2 ^ 12 * ow) ||| (BitVec.ofNat 64 lf <<< 20) =
      BitVec.ofNat 64 (1 + 2 ^ 8 * ri.val + 2 ^ 12 * ow + 2 ^ 20 * lf) := by
    rw [bv_or_shift_eq_add (by omega : 1 + 2 ^ 8 * ri.val + 2 ^ 12 * ow < 2 ^ 20) (by decide) (by omega)]; congr 1; omega
  rw [h1, h2, h3]; unfold w0PrfBgs
  rw [Nat.mod_eq_of_lt (by omega : ri.val < 16), Nat.mod_eq_of_lt how, Nat.mod_eq_of_lt hlf]

private theorem w0BgsGuard_rv64 (ri : Fin 12) (ow lf : Nat) (how : ow < 256) (hlf : lf < 16) :
    (((BitVec.ofNat 64 ri.val <<< 8) ||| 4#64) ||| (BitVec.ofNat 64 ow <<< 12)) ||| (BitVec.ofNat 64 lf <<< 20) =
      w0BgsGuard ri.val ow lf 0 := by
  have hri := ri.isLt
  have h1 : (BitVec.ofNat 64 ri.val <<< 8) ||| 4#64 = BitVec.ofNat 64 (4 + 2 ^ 8 * ri.val) := by
    rw [BitVec.or_comm, bv_or_shift_eq_add (by decide : 4 < 2 ^ 8) (by decide) (by omega)]; congr 1; omega
  have h2 : BitVec.ofNat 64 (4 + 2 ^ 8 * ri.val) ||| (BitVec.ofNat 64 ow <<< 12) =
      BitVec.ofNat 64 (4 + 2 ^ 8 * ri.val + 2 ^ 12 * ow) := by
    rw [bv_or_shift_eq_add (by omega : 4 + 2 ^ 8 * ri.val < 2 ^ 12) (by decide) (by omega)]; congr 1; omega
  have h3 : BitVec.ofNat 64 (4 + 2 ^ 8 * ri.val + 2 ^ 12 * ow) ||| (BitVec.ofNat 64 lf <<< 20) =
      BitVec.ofNat 64 (4 + 2 ^ 8 * ri.val + 2 ^ 12 * ow + 2 ^ 20 * lf) := by
    rw [bv_or_shift_eq_add (by omega : 4 + 2 ^ 8 * ri.val + 2 ^ 12 * ow < 2 ^ 20) (by decide) (by omega)]; congr 1; omega
  rw [h1, h2, h3]; unfold w0BgsGuard
  rw [Nat.mod_eq_of_lt (by omega : ri.val < 16), Nat.mod_eq_of_lt how, Nat.mod_eq_of_lt hlf]; simp

private theorem w0BgsLeaf_rv64 (ri : Fin 12) (ow lf : Nat) (how : ow < 256) (hlf : lf < 16) :
    (((BitVec.ofNat 64 ri.val <<< 8) ||| 8#64) ||| (BitVec.ofNat 64 ow <<< 12)) ||| (BitVec.ofNat 64 lf <<< 20) =
      w0BgsLeaf ri.val ow lf := by
  have hri := ri.isLt
  have h1 : (BitVec.ofNat 64 ri.val <<< 8) ||| 8#64 = BitVec.ofNat 64 (8 + 2 ^ 8 * ri.val) := by
    rw [BitVec.or_comm, bv_or_shift_eq_add (by decide : 8 < 2 ^ 8) (by decide) (by omega)]; congr 1; omega
  have h2 : BitVec.ofNat 64 (8 + 2 ^ 8 * ri.val) ||| (BitVec.ofNat 64 ow <<< 12) =
      BitVec.ofNat 64 (8 + 2 ^ 8 * ri.val + 2 ^ 12 * ow) := by
    rw [bv_or_shift_eq_add (by omega : 8 + 2 ^ 8 * ri.val < 2 ^ 12) (by decide) (by omega)]; congr 1; omega
  have h3 : BitVec.ofNat 64 (8 + 2 ^ 8 * ri.val + 2 ^ 12 * ow) ||| (BitVec.ofNat 64 lf <<< 20) =
      BitVec.ofNat 64 (8 + 2 ^ 8 * ri.val + 2 ^ 12 * ow + 2 ^ 20 * lf) := by
    rw [bv_or_shift_eq_add (by omega : 8 + 2 ^ 8 * ri.val + 2 ^ 12 * ow < 2 ^ 20) (by decide) (by omega)]; congr 1; omega
  rw [h1, h2, h3]; unfold w0BgsLeaf
  rw [Nat.mod_eq_of_lt (by omega : ri.val < 16), Nat.mod_eq_of_lt how, Nat.mod_eq_of_lt hlf]

private theorem w0BgsEdge_rv64 (ri : Fin 12) (ow d idx : Nat) (how : ow < 256) (hd : d < 8) (hidx : idx < 32) :
    ((((BitVec.ofNat 64 ri.val <<< 8) ||| 12#64) ||| (BitVec.ofNat 64 ow <<< 12)) ||| (BitVec.ofNat 64 d <<< 20)) ||| (BitVec.ofNat 64 idx <<< 23) =
      w0BgsEdge ri.val ow d idx 0 := by
  have hri := ri.isLt
  have h1 : (BitVec.ofNat 64 ri.val <<< 8) ||| 12#64 = BitVec.ofNat 64 (12 + 2 ^ 8 * ri.val) := by
    rw [BitVec.or_comm, bv_or_shift_eq_add (by decide : 12 < 2 ^ 8) (by decide) (by omega)]; congr 1; omega
  have h2 : BitVec.ofNat 64 (12 + 2 ^ 8 * ri.val) ||| (BitVec.ofNat 64 ow <<< 12) =
      BitVec.ofNat 64 (12 + 2 ^ 8 * ri.val + 2 ^ 12 * ow) := by
    rw [bv_or_shift_eq_add (by omega : 12 + 2 ^ 8 * ri.val < 2 ^ 12) (by decide) (by omega)]; congr 1; omega
  have h3 : BitVec.ofNat 64 (12 + 2 ^ 8 * ri.val + 2 ^ 12 * ow) ||| (BitVec.ofNat 64 d <<< 20) =
      BitVec.ofNat 64 (12 + 2 ^ 8 * ri.val + 2 ^ 12 * ow + 2 ^ 20 * d) := by
    rw [bv_or_shift_eq_add (by omega : 12 + 2 ^ 8 * ri.val + 2 ^ 12 * ow < 2 ^ 20) (by decide) (by omega)]; congr 1; omega
  have h4 : BitVec.ofNat 64 (12 + 2 ^ 8 * ri.val + 2 ^ 12 * ow + 2 ^ 20 * d) ||| (BitVec.ofNat 64 idx <<< 23) =
      BitVec.ofNat 64 (12 + 2 ^ 8 * ri.val + 2 ^ 12 * ow + 2 ^ 20 * d + 2 ^ 23 * idx) := by
    rw [bv_or_shift_eq_add (by omega : 12 + 2 ^ 8 * ri.val + 2 ^ 12 * ow + 2 ^ 20 * d < 2 ^ 23) (by decide) (by omega)]; congr 1; omega
  rw [h1, h2, h3, h4]; unfold w0BgsEdge
  rw [Nat.mod_eq_of_lt (by omega : ri.val < 16), Nat.mod_eq_of_lt how, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hidx]; simp

private theorem w0BgsMerge_rv64 (ri : Fin 12) (ow d p : Nat) (how : ow < 256) (hd : d < 8) (hp : p < 16) :
    ((((BitVec.ofNat 64 ri.val <<< 8) ||| 16#64) ||| (BitVec.ofNat 64 ow <<< 12)) ||| (BitVec.ofNat 64 d <<< 20)) ||| (BitVec.ofNat 64 p <<< 23) =
      w0BgsMerge ri.val ow d p := by
  have hri := ri.isLt
  have h1 : (BitVec.ofNat 64 ri.val <<< 8) ||| 16#64 = BitVec.ofNat 64 (16 + 2 ^ 8 * ri.val) := by
    rw [BitVec.or_comm, bv_or_shift_eq_add (by decide : 16 < 2 ^ 8) (by decide) (by omega)]; congr 1; omega
  have h2 : BitVec.ofNat 64 (16 + 2 ^ 8 * ri.val) ||| (BitVec.ofNat 64 ow <<< 12) =
      BitVec.ofNat 64 (16 + 2 ^ 8 * ri.val + 2 ^ 12 * ow) := by
    rw [bv_or_shift_eq_add (by omega : 16 + 2 ^ 8 * ri.val < 2 ^ 12) (by decide) (by omega)]; congr 1; omega
  have h3 : BitVec.ofNat 64 (16 + 2 ^ 8 * ri.val + 2 ^ 12 * ow) ||| (BitVec.ofNat 64 d <<< 20) =
      BitVec.ofNat 64 (16 + 2 ^ 8 * ri.val + 2 ^ 12 * ow + 2 ^ 20 * d) := by
    rw [bv_or_shift_eq_add (by omega : 16 + 2 ^ 8 * ri.val + 2 ^ 12 * ow < 2 ^ 20) (by decide) (by omega)]; congr 1; omega
  have h4 : BitVec.ofNat 64 (16 + 2 ^ 8 * ri.val + 2 ^ 12 * ow + 2 ^ 20 * d) ||| (BitVec.ofNat 64 p <<< 23) =
      BitVec.ofNat 64 (16 + 2 ^ 8 * ri.val + 2 ^ 12 * ow + 2 ^ 20 * d + 2 ^ 23 * p) := by
    rw [bv_or_shift_eq_add (by omega : 16 + 2 ^ 8 * ri.val + 2 ^ 12 * ow + 2 ^ 20 * d < 2 ^ 23) (by decide) (by omega)]; congr 1; omega
  rw [h1, h2, h3, h4]; unfold w0BgsMerge
  rw [Nat.mod_eq_of_lt (by omega : ri.val < 16), Nat.mod_eq_of_lt how, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hp]

private theorem decodedInMem_dig (s : MachineState) (d : HMsgDecoded) (hd : DecodedInMem s d)
    (ri : Fin 12) (j : Nat) (hj : j < if rowHasGuard ri.val then rowDepth ri.val + 1 else rowDepth ri.val) :
    s.getMem (ADDR_DIGS + BitVec.ofNat 64 (64 * ri.val + 8 * j)) = BitVec.ofNat 64 (bgsRoundDig d ri j) := by
  by_cases hr0 : ri.val = 0
  · have heq : ri = ⟨0, by decide⟩ := Fin.ext hr0; subst heq
    have hj4 : j < 4 := by simpa [rowHasGuard, rowDepth] using hj
    have hd0 : bgsRoundDig d ⟨0, by decide⟩ j = r0Digit d.rk0 ⟨j, hj4⟩ := by unfold bgsRoundDig; rw [dif_pos rfl, dif_pos hj4]
    rw [hd0]; simpa using hd.2.2.2.2.2.1 ⟨j, hj4⟩
  · by_cases hr5 : ri.val = 5
    · have heq : ri = ⟨5, by decide⟩ := Fin.ext hr5; subst heq
      have hj5 : j < 5 := by simpa [rowHasGuard, rowDepth] using hj
      have hd5 : bgsRoundDig d ⟨5, by decide⟩ j = rgDigit d.rkG5 ⟨j, hj5⟩ := by
        unfold bgsRoundDig; rw [dif_neg (by decide : (5 : Nat) ≠ 0), dif_pos rfl, dif_pos hj5]
      rw [hd5]; exact hd.2.2.2.2.2.2.2.1 ⟨j, hj5⟩
    · by_cases hr11 : ri.val = 11
      · have heq : ri = ⟨11, by decide⟩ := Fin.ext hr11; subst heq
        have hj4 : j < 4 := by simpa [rowHasGuard, rowDepth] using hj
        have hd11 : bgsRoundDig d ⟨11, by decide⟩ j = rlDigit d.rkL ⟨j, hj4⟩ := by
          unfold bgsRoundDig; rw [dif_neg (by decide : (11 : Nat) ≠ 0), dif_neg (by decide : (11 : Nat) ≠ 5), dif_pos rfl, dif_pos hj4]
        rw [hd11]; exact hd.2.2.2.2.2.2.2.2 ⟨j, hj4⟩
      · have hj4 : j < 4 := by simp [rowHasGuard, rowDepth, hr5, hr11] at hj; exact hj
        have hdg : bgsRoundDig d ri j = rglDigit (d.rkGL ⟨glRankIdx ri.val, by unfold glRankIdx; have := ri.isLt; split <;> omega⟩) ⟨j, hj4⟩ := by
          unfold bgsRoundDig; rw [dif_neg hr0, dif_neg hr5, dif_neg hr11, dif_pos hj4]
        rw [hdg]; exact hd.2.2.2.2.2.2.1 ri hr0 hr5 hr11 ⟨j, hj4⟩

private theorem decodedInMem_edge (s : MachineState) (d : HMsgDecoded) (hd : DecodedInMem s d) (ri : Fin 12) :
    s.getMem (ADDR_EDGES + BitVec.ofNat 64 (8 * ri.val)) = BitVec.ofNat 64 (bgsRoundLf d ri) := by
  unfold bgsRoundLf
  by_cases h11 : ri.val < 11
  · rw [dif_pos h11]; exact hd.2.2.1 ⟨ri.val, h11⟩
  · have heq : ri.val = 11 := by have := ri.isLt; omega
    rw [dif_neg h11, heq]; exact hd.2.2.2.1

private theorem bo_gcap_addr (ri : Fin 12) :
    (((BitVec.ofNat 64 (bgsShape ri).val <<< 3) + 0xfffd70#64) + BitVec.ofNat 64 (rowDepth ri.val)) =
      DATA_BASE + BitVec.ofNat 64 (544 + 8 * (bgsShape ri).val + rowDepth ri.val) := by
  fin_cases ri <;> decide

private theorem bo_ecap_addr (ri : Fin 12) (d : Fin 4) :
    (((BitVec.ofNat 64 (bgsShape ri).val <<< 3) + 0xfffd70#64) + BitVec.ofNat 64 d.val) =
      DATA_BASE + BitVec.ofNat 64 (544 + 8 * (bgsShape ri).val + d.val) := by
  fin_cases ri <;> fin_cases d <;> decide

private theorem bo_dig_addr (ri : Fin 12) (j : Fin 5) :
    ((BitVec.ofNat 64 ri.val <<< 6) + (BitVec.ofNat 64 j.val <<< 3)) + 0x1200#64 =
      ADDR_DIGS + BitVec.ofNat 64 (64 * ri.val + 8 * j.val) := by
  fin_cases ri <;> fin_cases j <;> decide

private theorem bo_narr_addr (idx : Nat) (hidx : idx < 178) :
    (BitVec.ofNat 64 idx <<< 5) + 0x2000#64 = ADDR_NARR + BitVec.ofNat 64 (32 * idx) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, bv_shl_ofNat_toNat idx 5 (by decide) (by omega)]
  simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega

private theorem bo_narr_addr8 (idx : Nat) (hidx : idx < 178) :
    (BitVec.ofNat 64 idx <<< 5) + 0x2000#64 + 8#64 = ADDR_NARR + BitVec.ofNat 64 (32 * idx + 8) := by
  rw [bo_narr_addr idx hidx, BitVec.add_assoc, bv_ofNat_add]

private theorem bo_narr_addr16 (idx : Nat) (hidx : idx < 178) :
    (BitVec.ofNat 64 idx <<< 5) + 0x2000#64 + 16#64 = ADDR_NARR + BitVec.ofNat 64 (32 * idx + 16) := by
  rw [bo_narr_addr idx hidx, BitVec.add_assoc, bv_ofNat_add]

private theorem bo_narr_addr_fold8 (idx : Nat) (hidx : idx < 178) :
    (BitVec.ofNat 64 idx <<< 5) + 0x2008#64 = ADDR_NARR + BitVec.ofNat 64 (32 * idx + 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, bv_shl_ofNat_toNat idx 5 (by decide) (by omega)]
  simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega

private theorem bo_narr_addr_fold16 (idx : Nat) (hidx : idx < 178) :
    (BitVec.ofNat 64 idx <<< 5) + 0x2010#64 = ADDR_NARR + BitVec.ofNat 64 (32 * idx + 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, bv_shl_ofNat_toNat idx 5 (by decide) (by omega)]
  simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega

private theorem bo_ostack_addr (k : Nat) (hk : k < 4) :
    0x1d00#64 + (BitVec.ofNat 64 k <<< 5) = ADDR_OSTACK + BitVec.ofNat 64 (32 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, bv_shl_ofNat_toNat k 5 (by decide) (by omega)]
  simp only [ADDR_OSTACK, BitVec.toNat_ofNat]; omega

private theorem bo_ostack_addr_fold0 (k : Nat) (hk : k < 4) :
    (BitVec.ofNat 64 k <<< 5) + 0x1d00#64 = ADDR_OSTACK + BitVec.ofNat 64 (32 * k) := by
  rw [BitVec.add_comm]; exact bo_ostack_addr k hk

private theorem bo_ostack_addr_fold8 (k : Nat) (hk : k < 4) :
    (BitVec.ofNat 64 k <<< 5) + 0x1d08#64 = ADDR_OSTACK + BitVec.ofNat 64 (32 * k + 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, bv_shl_ofNat_toNat k 5 (by decide) (by omega)]
  simp only [ADDR_OSTACK, BitVec.toNat_ofNat]; omega

private theorem bo_ostack_addr_fold16 (k : Nat) (hk : k < 4) :
    (BitVec.ofNat 64 k <<< 5) + 0x1d10#64 = ADDR_OSTACK + BitVec.ofNat 64 (32 * k + 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, bv_shl_ofNat_toNat k 5 (by decide) (by omega)]
  simp only [ADDR_OSTACK, BitVec.toNat_ofNat]; omega

/-- Fixed callee-register + stack-local invariant inside `bgs_build_owner`'s leaf/stack loops. -/
private def BoLoopInv (s : MachineState) (skSeed : Node) (d : HMsgDecoded) (ri : Fin 12)
    (ow : Nat) (nextBuf : Word) (nextRow : Nat → NodeC) (tap : Bool) : Prop :=
  s.getReg .x2 = BO_SP_FRAME ∧
  s.getReg .x8 = BitVec.ofNat 64 ri.val ∧
  s.getReg .x9 = BitVec.ofNat 64 ow ∧
  s.getReg .x18 = nextBuf ∧
  s.getReg .x19 = (if tap then 1#64 else 0#64) ∧
  s.getReg .x20 = BitVec.ofNat 64 d.pos.val ∧
  s.getReg .x21 = BitVec.ofNat 64 (rowDepth ri.val) ∧
  s.getReg .x22 = BitVec.ofNat 64 (bgsShape ri).val ∧
  s.getMem (BO_SP_FRAME + 104#64) = (if rowHasGuard ri.val then 1#64 else 0#64) ∧
  s.getMem (BO_SP_FRAME + 112#64) = BitVec.ofNat 64 (bgsEdgeBase ri) ∧
  s.getMem (BO_SP_FRAME + 120#64) = BitVec.ofNat 64 (bgsRoundLf d ri) ∧
  s.getMem (BO_SP_FRAME + 128#64) = BitVec.ofNat 64 (2 ^ rowDepth ri.val) ∧
  SkSeedInMem s skSeed ∧
  RodataAt s ∧
  DecodedInMem s d ∧
  (ri.val ≠ 11 → RowBufHolds s nextBuf 256 nextRow)

private def boSubWorkRanges (ri : Fin 12) (tap : Bool) (k : Nat) : List (Nat × Nat) :=
  let base :=
    [(0x1000, 0x1060),
     (ADDR_OSTACK.toNat, ADDR_OSTACK.toNat + 32 * k),
     (BO_SP_FRAME.toNat + 136, BO_SP_FRAME.toNat + 144)]
  if tap then
    let g := if rowHasGuard ri.val then
        [(ADDR_NARR.toNat + 32 * (bgsEdgeBase ri - 1), ADDR_NARR.toNat + 32 * bgsEdgeBase ri)]
      else []
    let e := if 0 < k then
        [(ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + (rowDepth ri.val - k)),
          ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + rowDepth ri.val))]
      else []
    g ++ e ++ base
  else base

private theorem boSubWorkRanges_disj_inv (ri : Fin 12) (tap : Bool) (k : Nat) (hk : k ≤ rowDepth ri.val)
    (nextBuf : Word) (hbuf : nextBuf = ADDR_ROW_A ∨ nextBuf = ADDR_ROW_B) :
    ∀ rng ∈ boSubWorkRanges ri tap k,
      16 ≤ rng.1 ∧
      rng.2 ≤ RODATA_LO ∧
      (rng.2 ≤ 0x1100 ∨ 0x1500 ≤ rng.1) ∧
      (rng.2 ≤ nextBuf.toNat ∨ nextBuf.toNat + 32 * 256 ≤ rng.1) ∧
      (rng.2 ≤ BO_SP_FRAME.toNat + 104 ∨ BO_SP_FRAME.toNat + 136 ≤ rng.1) := by
  have hlo_ge : 1 ≤ bgsEdgeBase ri ∨ rowHasGuard ri.val = false := by fin_cases ri <;> decide
  have hhi_le : bgsEdgeBase ri + rowDepth ri.val ≤ 49 := by fin_cases ri <;> decide
  intro rng hrng
  unfold boSubWorkRanges at hrng
  cases tap with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl <;> rcases hbuf with rfl | rfl <;>
      (simp only [ADDR_OSTACK, BO_SP_FRAME, RODATA_LO, DATA_BASE, ADDR_ROW_A, ADDR_ROW_B, BitVec.toNat_ofNat]
       have := rowDepth_le_4 ri.val; omega)
  | true =>
    simp only [↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with (hg | he) | (rfl | rfl | rfl)
    · split at hg
      · simp only [List.mem_singleton] at hg; subst hg
        rcases hbuf with rfl | rfl <;>
          (simp only [ADDR_NARR, BO_SP_FRAME, RODATA_LO, DATA_BASE, ADDR_ROW_A, ADDR_ROW_B, BitVec.toNat_ofNat]; omega)
      · simp at hg
    · split at he
      · simp only [List.mem_singleton] at he; subst he
        rcases hbuf with rfl | rfl <;>
          (simp only [ADDR_NARR, BO_SP_FRAME, RODATA_LO, DATA_BASE, ADDR_ROW_A, ADDR_ROW_B, BitVec.toNat_ofNat]; omega)
      · simp at he
    · rcases hbuf with rfl | rfl <;> (simp only [BO_SP_FRAME, RODATA_LO, DATA_BASE, ADDR_ROW_A, ADDR_ROW_B, BitVec.toNat_ofNat]; omega)
    · rcases hbuf with rfl | rfl <;>
        (simp only [ADDR_OSTACK, BO_SP_FRAME, RODATA_LO, DATA_BASE, ADDR_ROW_A, ADDR_ROW_B, BitVec.toNat_ofNat]
         have := rowDepth_le_4 ri.val; omega)
    · rcases hbuf with rfl | rfl <;> (simp only [BO_SP_FRAME, RODATA_LO, DATA_BASE, ADDR_ROW_A, ADDR_ROW_B, BitVec.toNat_ofNat]; omega)
where
  rowDepth_le_4 (r : Nat) : rowDepth r ≤ 4 := by unfold rowDepth; split <;> omega

private theorem BoLoopInv.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {skSeed : Node} {d : HMsgDecoded} {ri : Fin 12} {ow : Nat} {nextBuf : Word}
    {nextRow : Nat → NodeC} {tap : Bool}
    (hinv : BoLoopInv s skSeed d ri ow nextBuf nextRow tap)
    (hreg : ∀ r ∈ ([.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22] : List Reg), t.getReg r = s.getReg r)
    (hm : MemEqOutside ranges s t) (hbuf : nextBuf = ADDR_ROW_A ∨ nextBuf = ADDR_ROW_B)
    (hr : ∀ rng ∈ ranges,
      16 ≤ rng.1 ∧
      rng.2 ≤ RODATA_LO ∧
      (rng.2 ≤ 0x1100 ∨ 0x1500 ≤ rng.1) ∧
      (rng.2 ≤ nextBuf.toNat ∨ nextBuf.toNat + 32 * 256 ≤ rng.1) ∧
      (rng.2 ≤ BO_SP_FRAME.toNat + 104 ∨ BO_SP_FRAME.toNat + 136 ≤ rng.1)) :
    BoLoopInv t skSeed d ri ow nextBuf nextRow tap := by
  have hloc : ∀ off : Nat, 104 ≤ off → off < 136 →
      t.getMem (BO_SP_FRAME + BitVec.ofNat 64 off) = s.getMem (BO_SP_FRAME + BitVec.ofNat 64 off) := fun off h1 h2 =>
    hm _ (fun rng hrng => by
      have ha : (BO_SP_FRAME + BitVec.ofNat 64 off).toNat = BO_SP_FRAME.toNat + off := by
        simp only [BO_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [ha]; rcases (hr rng hrng).2.2.2.2 with h | h <;> omega)
  refine ⟨(hreg .x2 (by decide)).trans hinv.1, (hreg .x8 (by decide)).trans hinv.2.1,
    (hreg .x9 (by decide)).trans hinv.2.2.1, (hreg .x18 (by decide)).trans hinv.2.2.2.1,
    (hreg .x19 (by decide)).trans hinv.2.2.2.2.1, (hreg .x20 (by decide)).trans hinv.2.2.2.2.2.1,
    (hreg .x21 (by decide)).trans hinv.2.2.2.2.2.2.1, (hreg .x22 (by decide)).trans hinv.2.2.2.2.2.2.2.1,
    (hloc 104 (by decide) (by decide)).trans hinv.2.2.2.2.2.2.2.2.1,
    (hloc 112 (by decide) (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.1,
    (hloc 120 (by decide) (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.2.1,
    (hloc 128 (by decide) (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.2.2.1,
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.1.of_memEqOutside hm (fun rng hrng => (hr rng hrng).1),
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1.of_memEqOutside hm (fun rng hrng => (hr rng hrng).2.1),
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.of_memEqOutside hm (fun rng hrng => (hr rng hrng).2.2.1),
    fun hne => (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hne).of_memEqOutside hm
      (by rcases hbuf with rfl | rfl <;> decide) (fun rng hrng => (hr rng hrng).2.2.2.1)⟩

private def boLeafClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31]

private def boEdgeClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x24, .x25, .x26, .x28, .x29, .x30, .x31]

private def boSubClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31]

private def boLeafNext (ri : Fin 12) (ow : Nat) (nextRow : Nat → NodeC) (lf : Nat) : NodeC :=
  if ri.val = 11 then zeroNodeC else nextRow ((ow % 16) * 16 + lf)

/-! ### Section 3: Leaf Computation (`[57..173]`): Guard Chain + Optional Tap + Leaf Hash -/

private theorem bo_leaf_spec (skSeed : Node) (d : HMsgDecoded) (ri : Fin 12)
    (ow lf : Nat) (how : ow < 256) (hlf : lf < 2 ^ rowDepth ri.val)
    (nextBuf : Word) (hbuf : nextBuf = ADDR_ROW_A ∨ nextBuf = ADDR_ROW_B)
    (nextRow : Nat → NodeC) (tap : Bool) (s : MachineState)
    (hpc : s.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 57))
    (h23 : s.getReg .x23 = BitVec.ofNat 64 lf)
    (hinv : BoLoopInv s skSeed d ri ow nextBuf nextRow tap) :
    let gDig := bgsRoundDig d ri (rowDepth ri.val)
    let active := tap && decide (lf = bgsRoundLf d ri)
    let ideal := bgsOwnerLeafIdeal skSeed (BitVec.ofNat 64 d.pos.val) ri ow
      (boLeafNext ri ow nextRow) tap (bgsRoundLf d ri) gDig lf
    SimRun signImage s ideal 635
      (fun t res c =>
        t.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 174) ∧
        t.getReg .x23 = BitVec.ofNat 64 lf ∧
        t.getReg .x24 = res.root.1 ∧
        t.getReg .x25 = res.root.2.1.zeroExtend 64 ∧
        t.getReg .x26 = quint64 res.root.2.2 ∧
        t.getReg .x27 = 0#64 ∧
        (tap = true → rowHasGuard ri.val = true → lf = bgsRoundLf d ri →
          NarrNodeC t (bgsEdgeBase ri - 1) res.guard) ∧
        RegsPreserved boLeafClob s t ∧
        MemEqOutside (boSubWorkRanges ri active 0) s t ∧
        c.steps ≤ 635 ∧
        c.cycles ≤ 2950 ∧
        c.blocks = bgsSubBlocks ri 0) := by
  intro gDig active ideal
  have hlf16 : lf < 16 := lt_of_lt_of_le hlf (by unfold rowDepth; split <;> decide)
  have hsp : s.getReg .x2 = BO_SP_FRAME := hinv.1
  have h8 : s.getReg .x8 = BitVec.ofNat 64 ri.val := hinv.2.1
  have h9 : s.getReg .x9 = BitVec.ofNat 64 ow := hinv.2.2.1
  have h18 : s.getReg .x18 = nextBuf := hinv.2.2.2.1
  have h19 : s.getReg .x19 = if tap then 1#64 else 0#64 := hinv.2.2.2.2.1
  have h20 : s.getReg .x20 = BitVec.ofNat 64 d.pos.val := hinv.2.2.2.2.2.1
  have h21 : s.getReg .x21 = BitVec.ofNat 64 (rowDepth ri.val) := hinv.2.2.2.2.2.2.1
  have h22 : s.getReg .x22 = BitVec.ofNat 64 (bgsShape ri).val := hinv.2.2.2.2.2.2.2.1
  have hm104 := hinv.2.2.2.2.2.2.2.2.1
  have hm112 := hinv.2.2.2.2.2.2.2.2.2.1
  have hm120 := hinv.2.2.2.2.2.2.2.2.2.2.1
  have hsk := hinv.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hro := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdec := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrow := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- Phase A: Guard (`[57..143]` -> `[144]`)
  let guardIdeal : OracleComp HashSpec (NodeC × NodeC) :=
    if rowHasGuard ri.val then
      qQuery (reqPrfBgs ri.val ow lf (BitVec.ofNat 64 d.pos.val) skSeed) >>= fun prfAns =>
      chainTapIdealC (w0BgsGuard ri.val ow lf 0) (BitVec.ofNat 64 d.pos.val) 24
        (rowCap ri.val (rowDepth ri.val)) gDig (loNodeC prfAns) (tap && decide (lf = bgsRoundLf d ri))
    else pure (zeroNodeC, zeroNodeC)
  have hstChkG := symRun_reloc boSymChkG boIndepChkG (boSub 57 2 boBlkChkG rfl (by decide)) s hpc
    (by simp only [Result.obligs, boSymChkG.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]; decide)
  set s1 := boSymChkG.res.st.toState s (boSymChkG.res.pc.eval s + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 57)) - 0x1000#64)) with hs1
  have hregChkG : RegsPreserved [.x5] s s1 := SymState.regsPreserved (by decide) s _
  have hmemChkG : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil boMemNilChkG s _
  have hGuard : SimRun signImage s guardIdeal 555
      (fun u gPair c1 =>
        u.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 144) ∧
        u.getReg .x10 = gPair.1.1 ∧
        u.getReg .x11 = gPair.1.2.1.zeroExtend 64 ∧
        u.getReg .x12 = quint64 gPair.1.2.2 ∧
        (tap = true → rowHasGuard ri.val = true → lf = bgsRoundLf d ri →
          NarrNodeC u (bgsEdgeBase ri - 1) gPair.2) ∧
        RegsPreserved boLeafClob s u ∧
        MemEqOutside (boSubWorkRanges ri active 0) s u ∧
        c1.steps ≤ 555 ∧
        c1.cycles ≤ 2650 ∧
        c1.blocks = (if rowHasGuard ri.val then 1 + rowCap ri.val (rowDepth ri.val) else 0)) := by
    dsimp only [guardIdeal]
    cases hrg : rowHasGuard ri.val with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hs1_pc : s1.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 141) := by
        rw [hs1, SymState.toState_pc]; simp only [boSymChkG.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hsp, hm104, hrg, Bool.false_eq_true, ↓reduceIte]; decide
      have hstNG := symRun_reloc boSymNoG boIndepNoG (boSub 141 3 boBlkNoG rfl (by decide)) s1 hs1_pc
        (by simp [Result.obligs, boSymNoG.res, Oblig.all])
      set u := boSymNoG.res.st.toState s1 (boSymNoG.res.pc.eval s1 + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 141)) - 0x1000#64)) with hu
      have hu_pc : u.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 144) := by rw [hu, SymState.toState_pc]; simp only [boSymNoG.res, E.eval]; decide
      have hregNG : RegsPreserved [.x10, .x11, .x12] s1 u := SymState.regsPreserved (by decide) s1 _
      have hmemNG : ∀ a, u.getMem a = s1.getMem a := SymState.memEq_of_nil boMemNilNoG s1 _
      refine (SimRun.of_steps_val (zeroNodeC, zeroNodeC) (hstChkG.trans hstNG)).conseq (by simp [boSymChkG.res, boSymNoG.res]) ?_
      rintro u' gP c ⟨rfl, rfl, rfl⟩ _
      exact ⟨hu_pc, by simp [hu, boSymNoG.res, RegFile.get, E.eval, zeroNodeC],
        by simp [hu, boSymNoG.res, RegFile.get, E.eval, zeroNodeC],
        by simp [hu, boSymNoG.res, RegFile.get, E.eval, zeroNodeC, quint64],
        fun _ h => by simp [hrg] at h,
        fun r hr => (hregNG r (fun hm => hr (reg_mem_of_subset rfl hm))).trans (hregChkG r (fun hm => hr (reg_mem_of_subset rfl hm))),
        fun a _ => (hmemNG a).trans (hmemChkG a),
        by simp only [boSymChkG.res, boSymNoG.res]; decide,
        by simp only [boSymChkG.res, boSymNoG.res]; decide, rfl⟩
    | true =>
      simp only [↓reduceIte]
      have hcap_le : rowCap ri.val (rowDepth ri.val) ≤ 14 := by
        fin_cases ri <;> simp [rowHasGuard, rowCap, rowDepth, capListGL, capListG, capListL] at hrg ⊢
      have hdig_le : gDig ≤ rowCap ri.val (rowDepth ri.val) :=
        bgsRoundDig_le_cap d ri (rowDepth ri.val) (by simp [hrg])
      have hdepth_lt5 : rowDepth ri.val < 5 := by unfold rowDepth; split <;> decide
      have hcap_byte : shapeCapByte (bgsShape ri) ⟨rowDepth ri.val, hdepth_lt5⟩ = rowCap ri.val (rowDepth ri.val) :=
        shapeCapByte_eq_rowCap ri ⟨rowDepth ri.val, hdepth_lt5⟩ (by simp [hrg])
      have hs1_pc : s1.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 59) := by
        rw [hs1, SymState.toState_pc]; simp only [boSymChkG.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hsp, hm104, hrg, ↓reduceIte]; decide
      -- `[59..80]` prepare `reqPrfBgs`
      have hstPP := symRun_reloc boSymPrfPre boIndepPrfPre (boSub 59 22 boBlkPrfPre rfl (by decide)) s1 hs1_pc
        (by simp [Result.obligs, boSymPrfPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
      set s2 := boSymPrfPre.res.st.toState s1 (boSymPrfPre.res.pc.eval s1 + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 59)) - 0x1000#64)) with hs2
      have hs2_pc : s2.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 81) := by rw [hs2, SymState.toState_pc]; simp only [boSymPrfPre.res, E.eval]; decide
      have hregPP : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s1 s2 := SymState.regsPreserved (by decide) s1 _
      have hmemPP : MemEqOutside hashBufRange s1 s2 := by
        rw [hs2]; apply SymState.memEqOutside s1 _
        intro kv hkv a ha; have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
        simp only [boSymPrfPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (intro heq; simp only [Addr.eval, E.eval, BitVec.add_zero] at heq; have := congrArg BitVec.toNat heq; simp at h0 this; omega)
      have hf_prf : fetch signImage s2 = some (.base .ECALL) := by
        rw [CodeAt.fetch_at codeAt_SG_bgs_build_owner 81 0x00000073#32 rfl s2 hs2_pc, decode_ecall]
      have hs2_5 : s2.getReg .x5 = 0#64 := by simp [hs2, boSymPrfPre.res, RegFile.get, E.eval]
      have hs2_10 : s2.getReg .x10 = ADDR_HBUF := by simp [hs2, boSymPrfPre.res, RegFile.get, E.eval, ADDR_HBUF]
      have hs2_11 : s2.getReg .x11 = 64#64 := by simp [hs2, boSymPrfPre.res, RegFile.get, E.eval]
      have hs2_12 : s2.getReg .x12 = ADDR_HOUT := by simp [hs2, boSymPrfPre.res, RegFile.get, E.eval, ADDR_HOUT]
      have hv_prf : hashArgumentsValid s2 = true :=
        hashArgumentsValid_of s2 ADDR_HBUF ADDR_HOUT 1 hs2_10 hs2_11 hs2_12 le_rfl (by decide) (by decide) (by decide) (by decide)
      have hq_prf : hashInput s2 = reqPrfBgs ri.val ow lf (BitVec.ofNat 64 d.pos.val) skSeed := by
        unfold reqPrfBgs
        apply hashInput_eq_qBlock1 s2 ADDR_HBUF hs2_10 hs2_11 (by decide) (by decide)
        · rw [hs2, SymState.toState_getMem]
          simp only [boSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF,
            hregChkG .x8 (by decide), h8, hregChkG .x9 (by decide), h9, hregChkG .x23 (by decide), h23,
            show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl,
            show (20#64 : Word).toNat % 64 = 20 from rfl, ↓reduceIte]
          exact w0PrfBgs_rv64 ri ow lf how hlf16
        · rw [hs2, SymState.toState_getMem]
          simp [boSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hregChkG .x20 (by decide), h20]
        · rw [hs2, SymState.toState_getMem]
          simp [boSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hmemChkG, hsk.1]
        · rw [hs2, SymState.toState_getMem]
          simp [boSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hmemChkG, hsk.2]
        · rw [hs2, SymState.toState_getMem]; simp [boSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
        · rw [hs2, SymState.toState_getMem]; simp [boSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
        · rw [hs2, SymState.toState_getMem]; simp [boSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
        · rw [hs2, SymState.toState_getMem]; simp [boSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
      have hprePrf := SimRun.steps_then (hstChkG.trans hstPP) (SimRun.of_hash hf_prf hs2_5 hv_prf hq_prf)
      refine (SimRun.bind_flat hprePrf (m₂ := 526)
        (Q := fun u (gPair : NodeC × NodeC) c =>
          u.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 144) ∧
          u.getReg .x10 = gPair.1.1 ∧
          u.getReg .x11 = gPair.1.2.1.zeroExtend 64 ∧
          u.getReg .x12 = quint64 gPair.1.2.2 ∧
          (tap = true → rowHasGuard ri.val = true → lf = bgsRoundLf d ri →
            NarrNodeC u (bgsEdgeBase ri - 1) gPair.2) ∧
          RegsPreserved boLeafClob s u ∧
          MemEqOutside (boSubWorkRanges ri active 0) s u ∧
          c.steps ≤ 555 ∧ c.cycles ≤ 2650 ∧ c.blocks = 1 + rowCap ri.val (rowDepth ri.val))
        (fun s3 prfAns cA hPA _ => by
          obtain ⟨cA', ⟨rfl, rfl⟩, _, hcA_eq⟩ := hPA
          set s3w := writeHash s2 prfAns with hs3w
          have hs3w_pc : s3w.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 82) := by rw [hs3w, writeHash_pc, hs2_pc]; decide
          have hmem03 : MemEqOutside hashBufRange s s3w := fun a ha => by
            have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
            rw [hs3w, writeHash_getMem_ne s2 prfAns a, hmemPP a ha, hmemChkG a]
            all_goals (rw [hs2_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
          have hreg03 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s s3w := fun r hr => by
            rw [hs3w, writeHash_getReg, hregPP r hr, hregChkG r (fun hm => hr (reg_mem_of_subset rfl hm))]
          have hw3 := writeHash_getMem_words s2 prfAns; rw [hs2_12] at hw3
          -- `[82]` JAL `hout_nodec` (`0x110c`)
          have hfjH : fetch signImage s3w = some (.base (.JAL .x1 (-2800#21))) := by
            rw [CodeAt.fetch_at codeAt_SG_bgs_build_owner 82 0xd10ff0ef#32 rfl s3w hs3w_pc]; rfl
          have hstJH := Steps.of_jal_ra hfjH
          set s3a := (s3w.setReg .x1 (s3w.pc + 4#64)).setPC (s3w.pc + signExtend21 (-2800#21)) with hs3a
          obtain ⟨s4, hstH, hs4_pc, hs4_10, hs4_11, hs4_12, hregH, hmemH⟩ :=
            houtNodeC_spec codeAt_SG_hout_nodec s3a (by change s3w.pc + _ = _; rw [hs3w_pc]; decide)
              prfAns hw3.1 hw3.2.1 hw3.2.2.1 hw3.2.2.2
          have hs4_pc' : s4.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 83) := by rw [hs4_pc, hs3a, jal_getReg_x1, hs3w_pc]; decide
          have hreg04 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12] s s4 := fun r hr => by
            rw [hregH r (fun hm => hr (reg_mem_of_subset rfl hm)), hs3a, jal_getReg_ne _ _ _ (fun h => hr (by simp [h])),
              hreg03 r (fun hm => hr (reg_mem_of_subset rfl hm))]
          have hmem04 : MemEqOutside hashBufRange s s4 := fun a ha => by rw [hmemH a, hs3a, jal_getMem, hmem03 a ha]
          -- `[83..87]` compute guard cap addr + `[88]` LBU
          have hstCA := symRun_reloc boSymGCapAddr boIndepGCapAddr (boSub 83 5 boBlkGCapAddr rfl (by decide)) s4 hs4_pc'
            (by simp [Result.obligs, boSymGCapAddr.res, Oblig.all])
          set s4a := boSymGCapAddr.res.st.toState s4 (boSymGCapAddr.res.pc.eval s4 + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 83)) - 0x1000#64)) with hs4a
          have hs4a_pc : s4a.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 88) := by rw [hs4a, SymState.toState_pc]; simp only [boSymGCapAddr.res, E.eval]; decide
          have hregCA : RegsPreserved [.x5, .x6] s4 s4a := SymState.regsPreserved (by decide) s4 _
          have hmemCA : ∀ a, s4a.getMem a = s4.getMem a := SymState.memEq_of_nil boMemNilGCapAddr s4 _
          have hs4a_5 : s4a.getReg .x5 = DATA_BASE + BitVec.ofNat 64 (544 + 8 * (bgsShape ri).val + rowDepth ri.val) := by
            rw [hs4a, SymState.toState_getReg]
            simp only [boSymGCapAddr.res, RegFile.get, E.eval, BinOp.eval,
              hreg04 .x21 (by decide), h21, hreg04 .x22 (by decide), h22,
              show (3#64 : Word).toNat % 64 = 3 from rfl]
            exact bo_gcap_addr ri
          have hfLbu1 : fetch signImage s4a = some (.base (.LBU .x7 .x5 0#12)) := by
            rw [CodeAt.fetch_at codeAt_SG_bgs_build_owner 88 0x0002c383#32 rfl s4a hs4a_pc]; rfl
          have hstLbu1 := Steps.of_lbu hfLbu1 (by rw [hs4a_5]; fin_cases ri <;> decide)
          set s4b := (s4a.setReg .x7 ((s4a.getByte (s4a.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s4a.pc + 4#64) with hs4b
          have hs4b_pc : s4b.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 89) := by change s4a.pc + 4#64 = _; rw [hs4a_pc]; decide
          have hs4b_7 : s4b.getReg .x7 = BitVec.ofNat 64 (rowCap ri.val (rowDepth ri.val)) := by
            have hro4a : RodataAt s4a := hro.of_memEqOutside (fun a ha => (hmemCA a).trans (hmem04 a ha))
              (fun rng hrng => by simp [hashBufRange] at hrng; subst hrng; decide)
            rw [hs4b, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs4a_5]
            change (s4a.getByte (DATA_BASE + BitVec.ofNat 64 (544 + 8 * (bgsShape ri).val + rowDepth ri.val) + 0#64)).zeroExtend 64 = _
            rw [BitVec.add_zero, hro4a.shapeCap (bgsShape ri) ⟨rowDepth ri.val, hdepth_lt5⟩, hcap_byte]
            exact bv_ofNat_zext8 _ (by omega)
          -- `[89..98]` prepare `a3..a6` and branch on `s3 = 0`
          have hstGP := symRun_reloc boSymGPrep boIndepGPrep (boSub 89 10 boBlkGPrep rfl (by decide)) s4b hs4b_pc
            (by simp [Result.obligs, boSymGPrep.res, Oblig.all])
          set s5 := boSymGPrep.res.st.toState s4b (boSymGPrep.res.pc.eval s4b + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 89)) - 0x1000#64)) with hs5
          have hregGP : RegsPreserved [.x5, .x13, .x14, .x15, .x16] s4b s5 := SymState.regsPreserved (by decide) s4b _
          have hmemGP : ∀ a, s5.getMem a = s4b.getMem a := SymState.memEq_of_nil boMemNilGPrep s4b _
          have hreg05 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16] s s5 := fun r hr => by
            rw [hregGP r (fun hm => hr (reg_mem_of_subset rfl hm)), hs4b, MachineState.getReg_setPC,
              MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h])),
              hregCA r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg04 r (fun hm => hr (reg_mem_of_subset rfl hm))]
          have hmem05 : MemEqOutside hashBufRange s s5 := fun a ha => by
            rw [hmemGP a, hs4b, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemCA a, hmem04 a ha]
          have hs5_10 : s5.getReg .x10 = (loNodeC prfAns).1 := by
            rw [hregGP .x10 (by decide), hs4b, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregCA .x10 (by decide), hs4_10]
          have hs5_11 : s5.getReg .x11 = (loNodeC prfAns).2.1.zeroExtend 64 := by
            rw [hregGP .x11 (by decide), hs4b, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregCA .x11 (by decide), hs4_11]
          have hs5_12 : s5.getReg .x12 = quint64 (loNodeC prfAns).2.2 := by
            rw [hregGP .x12 (by decide), hs4b, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregCA .x12 (by decide), hs4_12]
          have hs5_13 : s5.getReg .x13 = w0BgsGuard ri.val ow lf 0 := by
            rw [hs5, SymState.toState_getReg]
            simp only [boSymGPrep.res, RegFile.get, E.eval, BinOp.eval,
              hs4b, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ Reg.x8),
              MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ Reg.x9),
              MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ Reg.x23),
              hregCA .x8 (by decide), hreg04 .x8 (by decide), h8,
              hregCA .x9 (by decide), hreg04 .x9 (by decide), h9,
              hregCA .x23 (by decide), hreg04 .x23 (by decide), h23,
              show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl,
              show (20#64 : Word).toNat % 64 = 20 from rfl]
            exact w0BgsGuard_rv64 ri ow lf how hlf16
          have hs5_14 : s5.getReg .x14 = BitVec.ofNat 64 d.pos.val := by
            rw [hs5, SymState.toState_getReg]
            simp only [boSymGPrep.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero,
              hs4b, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ Reg.x20),
              hregCA .x20 (by decide), hreg04 .x20 (by decide), h20]
          have hs5_15 : s5.getReg .x15 = 24#64 := by simp [hs5, boSymGPrep.res, RegFile.get, E.eval]
          have hs5_16 : s5.getReg .x16 = 0#64 := by simp [hs5, boSymGPrep.res, RegFile.get, E.eval]
          have hs5_7 : s5.getReg .x7 = BitVec.ofNat 64 (rowCap ri.val (rowDepth ri.val)) := by rw [hregGP .x7 (by decide), hs4b_7]
          have hstTo5 : Steps signImage s3w _ _ s5 := (((hstJH.trans hstH).trans hstCA).trans hstLbu1).trans hstGP
          -- Helper for the non-tapped branch (`u` at `[138]`)
          have hFullFrom : ∀ (u : MachineState) (stPre cycPre : Nat),
              stPre ≤ 35 → cycPre ≤ 45 →
              Steps signImage s3w stPre cycPre u →
              u.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 138) →
              u.getReg .x7 = BitVec.ofNat 64 (rowCap ri.val (rowDepth ri.val)) →
              u.getReg .x10 = (loNodeC prfAns).1 → u.getReg .x11 = (loNodeC prfAns).2.1.zeroExtend 64 →
              u.getReg .x12 = quint64 (loNodeC prfAns).2.2 → u.getReg .x13 = w0BgsGuard ri.val ow lf 0 →
              u.getReg .x14 = BitVec.ofNat 64 d.pos.val → u.getReg .x15 = 24#64 → u.getReg .x16 = 0#64 →
              RegsPreserved boLeafClob s u → MemEqOutside hashBufRange s u →
              (tap && decide (lf = bgsRoundLf d ri)) = false →
              SimRun signImage s3w
                (chainTapIdealC (w0BgsGuard ri.val ow lf 0) (BitVec.ofNat 64 d.pos.val) 24
                  (rowCap ri.val (rowDepth ri.val)) gDig (loNodeC prfAns) false) 526
                (fun v gPair c2 =>
                  v.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 144) ∧
                  v.getReg .x10 = gPair.1.1 ∧ v.getReg .x11 = gPair.1.2.1.zeroExtend 64 ∧ v.getReg .x12 = quint64 gPair.1.2.2 ∧
                  (tap = true → rowHasGuard ri.val = true → lf = bgsRoundLf d ri → NarrNodeC v (bgsEdgeBase ri - 1) gPair.2) ∧
                  RegsPreserved boLeafClob s v ∧ MemEqOutside (boSubWorkRanges ri active 0) s v ∧
                  (cA.add c2).steps ≤ 555 ∧ (cA.add c2).cycles ≤ 2650 ∧ (cA.add c2).blocks = 1 + rowCap ri.val (rowDepth ri.val)) := by
            intro u stPre cycPre hstP hcycP hstU hupc hu7 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hregU hmemU hntap
            have hstGF := symRun_reloc boSymGFull boIndepGFull (boSub 138 1 boBlkGFull rfl (by decide)) u hupc
              (by simp [Result.obligs, boSymGFull.res, Oblig.all])
            set u1 := boSymGFull.res.st.toState u (boSymGFull.res.pc.eval u + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 138)) - 0x1000#64)) with hu1
            have hu1_pc : u1.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 139) := by rw [hu1, SymState.toState_pc]; simp only [boSymGFull.res, E.eval]; decide
            have hregGF : RegsPreserved [.x17] u u1 := SymState.regsPreserved (by decide) u _
            have hmemGF : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil boMemNilGFull u _
            have hfjR : fetch signImage u1 = some (.base (.JAL .x1 (-2764#21))) := by
              rw [CodeAt.fetch_at codeAt_SG_bgs_build_owner 139 0xd34ff0ef#32 rfl u1 hu1_pc]; rfl
            have hstJR := Steps.of_jal_ra hfjR
            set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 (-2764#21)) with hu2
            have hrc := runChainC_spec codeAt_SG_run_chain_c u2 (by change u1.pc + _ = _; rw [hu1_pc]; decide)
              (w0BgsGuard ri.val ow lf 0) (BitVec.ofNat 64 d.pos.val) 24 0 (rowCap ri.val (rowDepth ri.val))
              (by decide) (by omega) (loNodeC prfAns)
              (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hregGF .x10 (by decide), hu10])
              (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hregGF .x11 (by decide), hu11])
              (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hregGF .x12 (by decide), hu12])
              (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hregGF .x13 (by decide), hu13])
              (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hregGF .x14 (by decide), hu14])
              (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hregGF .x15 (by decide), hu15])
              (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hregGF .x16 (by decide), hu16])
              (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hu1, SymState.toState_getReg]; simp [boSymGFull.res, RegFile.get, E.eval, hu7])
            unfold chainTapIdealC; simp only [Bool.false_eq_true, ↓reduceIte]
            refine (SimRun.bind_flat (SimRun.steps_then ((hstU.trans hstGF).trans hstJR) hrc) (m₂ := 1) (fun u3 top cB hPB _ => by
              obtain ⟨cB', ⟨hu3_pc, hu3_10, hu3_11, hu3_12, hregRC, hmemRC, hcB_st, hcB_cyc, hcB_blk, _⟩, _, hcB_eq⟩ := hPB
              have hu3_pc' : u3.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 140) := by rw [hu3_pc, hu2, jal_getReg_x1, hu1_pc]; decide
              have hstJ := symRun_reloc boSymGFullJmp boIndepGFullJmp (boSub 140 1 boBlkGFullJmp rfl (by decide)) u3 hu3_pc'
                (by simp [Result.obligs, boSymGFullJmp.res, Oblig.all])
              set v := boSymGFullJmp.res.st.toState u3 (boSymGFullJmp.res.pc.eval u3 + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 140)) - 0x1000#64)) with hv
              have hv_pc : v.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 144) := by rw [hv, SymState.toState_pc]; simp only [boSymGFullJmp.res, E.eval]; decide
              have hregJ : ∀ r, v.getReg r = u3.getReg r := fun r => by rw [hv, SymState.toState_getReg]; cases r <;> rfl
              have hmemJ : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil boMemNilGFullJmp u3 _
              refine (SimRun.of_steps_val (top, zeroNodeC) hstJ).conseq (by simp [boSymGFullJmp.res]) ?_
              rintro v' gP c0 ⟨rfl, rfl, rfl⟩ _
              refine ⟨hv_pc, (hregJ .x10).trans hu3_10, (hregJ .x11).trans hu3_11, (hregJ .x12).trans hu3_12,
                fun ht _ hlfEq => by simp [ht, hlfEq] at hntap,
                fun r hr => by
                  rw [hregJ r, hregRC r (fun hm => hr (reg_mem_of_subset rfl hm)), hu2,
                    jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
                    hregGF r (fun hm => hr (reg_mem_of_subset rfl hm)), hregU r hr],
                fun a ha => by
                  have hhb : ∀ rng ∈ hashBufRange, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := fun rng hrng => by
                    simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng
                    exact ha (0x1000, 0x1060) (by unfold boSubWorkRanges; cases active <;> simp)
                  rw [hmemJ a, hmemRC a hhb, hu2, jal_getMem, hmemGF a, hmemU a hhb],
                by rw [hcA_eq, hcB_eq]; simp only [ExecCost.add, boSymChkG.res, boSymPrfPre.res, boSymGFull.res, boSymGFullJmp.res] at hcB_st ⊢; omega,
                by rw [hcA_eq, hcB_eq]; simp only [ExecCost.add, boSymChkG.res, boSymPrfPre.res, boSymGFull.res, boSymGFullJmp.res,
                  ORACLE_QUERY_RISCV_CYCLES, reqPrfBgs, qBlock1, Query.blocks] at hcB_cyc ⊢; omega,
                by rw [hcA_eq, hcB_eq]; simp only [ExecCost.add, hcB_blk, reqPrfBgs, qBlock1, Query.blocks]; omega⟩)).conseq
              (by simp [boSymGFull.res]; omega) (fun _ _ _ h _ => h)
          cases htap : tap with
          | false =>
            simp only [Bool.false_and]
            have hs5_pc : s5.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 138) := by
              rw [hs5, SymState.toState_pc]; simp only [boSymGPrep.res, E.eval, CmpOp.eval,
                hs4b, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ Reg.x19),
                hregCA .x19 (by decide), hreg04 .x19 (by decide), h19, htap, Bool.false_eq_true, ↓reduceIte]; decide
            exact (hFullFrom s5 _ _ (by simp [boSymGCapAddr.res, boSymGPrep.res]) (by simp [boSymGCapAddr.res, boSymGPrep.res])
              hstTo5 hs5_pc hs5_7 hs5_10 hs5_11 hs5_12 hs5_13 hs5_14 hs5_15 hs5_16
              (hreg05.mono (fun _ h => reg_mem_of_subset rfl h)) hmem05 (by simp [htap])).conseq le_rfl
              (fun _ _ _ h _ => by simpa [htap] using h)
          | true =>
            have hs5_pc : s5.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 99) := by
              rw [hs5, SymState.toState_pc]; simp only [boSymGPrep.res, E.eval, CmpOp.eval,
                hs4b, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ Reg.x19),
                hregCA .x19 (by decide), hreg04 .x19 (by decide), h19, htap, ↓reduceIte]; decide
            have hs5_sp : s5.getReg .x2 = BO_SP_FRAME := by rw [hreg05 .x2 (by decide), hsp]
            have hs5_m120 : s5.getMem (BO_SP_FRAME + 120#64) = BitVec.ofNat 64 (bgsRoundLf d ri) := by
              rw [hmem05 _ (fun rng hrng => by simp [hashBufRange] at hrng; subst hrng; right; decide)]; exact hm120
            have hstCL := symRun_reloc boSymGChkLf boIndepGChkLf (boSub 99 2 boBlkGChkLf rfl (by decide)) s5 hs5_pc
              (by simp only [Result.obligs, boSymGChkLf.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs5_sp]; decide)
            set s6 := boSymGChkLf.res.st.toState s5 (boSymGChkLf.res.pc.eval s5 + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 99)) - 0x1000#64)) with hs6
            have hregCL : RegsPreserved [.x5] s5 s6 := SymState.regsPreserved (by decide) s5 _
            have hmemCL : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil boMemNilGChkLf s5 _
            by_cases hlfEq : lf = bgsRoundLf d ri
            · -- Tapped guard branch (`[101..137]`): split `run_chain_c(0, cap-dig)`, store `NARR[edgeBase-1]`, `run_chain_c(cap-dig, dig)`
              have hact : active = true := by simp [active, htap, hlfEq]
              simp only [Bool.true_and, decide_eq_true hlfEq, hact]
              have hs6_pc : s6.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 101) := by
                rw [hs6, SymState.toState_pc]; simp only [boSymGChkLf.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, bne,
                  hs5_sp, hs5_m120, hreg05 .x23 (by decide), h23, hlfEq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; decide
              have hs6_8 : s6.getReg .x8 = BitVec.ofNat 64 ri.val := by rw [hregCL .x8 (by decide), hreg05 .x8 (by decide), h8]
              have hs6_21 : s6.getReg .x21 = BitVec.ofNat 64 (rowDepth ri.val) := by rw [hregCL .x21 (by decide), hreg05 .x21 (by decide), h21]
              have hs6_2 : s6.getReg .x2 = BO_SP_FRAME := by rw [hregCL .x2 (by decide), hs5_sp]
              have hstT1 := symRun_reloc boSymGTap1 boIndepGTap1 (boSub 101 9 boBlkGTap1 rfl (by decide)) s6 hs6_pc
                (by simp only [Result.obligs, boSymGTap1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                      hs6_8, hs6_21, hs6_2, show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
                      bo_dig_addr ri ⟨rowDepth ri.val, hdepth_lt5⟩, and_true, true_and]
                    constructor <;> (fin_cases ri <;> decide))
              set s7 := boSymGTap1.res.st.toState s6 (boSymGTap1.res.pc.eval s6 + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 101)) - 0x1000#64)) with hs7
              have hs7_pc : s7.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 110) := by rw [hs7, SymState.toState_pc]; simp only [boSymGTap1.res, E.eval]; decide
              have hregT1 : RegsPreserved [.x5, .x6, .x17, .x28] s6 s7 := SymState.regsPreserved (by decide) s6 _
              have hmemT1 : MemEqOutside [(BO_SP_FRAME.toNat + 136, BO_SP_FRAME.toNat + 144)] s6 s7 := by
                rw [hs7]; apply SymState.memEqOutside s6 _
                intro kv hkv a ha; have h0 := ha (BO_SP_FRAME.toNat + 136, BO_SP_FRAME.toNat + 144) (by simp)
                simp only [boSymGTap1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
                subst hkv; intro heq; simp only [Addr.eval, E.eval, hs6_2] at heq
                have := congrArg BitVec.toNat heq; simp only [BO_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
              have hs6_dig : s6.getMem (ADDR_DIGS + BitVec.ofNat 64 (64 * ri.val + 8 * rowDepth ri.val)) = BitVec.ofNat 64 gDig := by
                rw [hmemCL, hmem05 _ (fun rng hrng => by simp [hashBufRange] at hrng; subst hrng; right; fin_cases ri <;> decide)]
                exact decodedInMem_dig s d hdec ri (rowDepth ri.val) (by simp [hrg])
              have hs7_17 : s7.getReg .x17 = BitVec.ofNat 64 (rowCap ri.val (rowDepth ri.val) - gDig) := by
                rw [hs7, SymState.toState_getReg]
                simp only [boSymGTap1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
                  hs6_8, hs6_21, hregCL .x7 (by decide), hs5_7,
                  show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
                  bo_dig_addr ri ⟨rowDepth ri.val, hdepth_lt5⟩, hs6_dig]
                exact bv_ofNat_sub hdig_le (by omega)
              have hs7_sp136 : s7.getMem (BO_SP_FRAME + 136#64) = w0BgsGuard ri.val ow lf 0 := by
                rw [hs7, SymState.toState_getMem]
                simp only [boSymGTap1.res, memEval, Addr.eval, E.eval, hs6_2, ↓reduceIte, hregCL .x13 (by decide), hs5_13]
              -- `[110]` JAL `run_chain_c(0, cap - gDig)`
              have hfjR1 : fetch signImage s7 = some (.base (.JAL .x1 (-2648#21))) := by
                rw [CodeAt.fetch_at codeAt_SG_bgs_build_owner 110 0xda8ff0ef#32 rfl s7 hs7_pc]; rfl
              have hstJR1 := Steps.of_jal_ra hfjR1
              set s7a := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 (-2648#21)) with hs7a
              have hrc1 := runChainC_spec codeAt_SG_run_chain_c s7a (by change s7.pc + _ = _; rw [hs7_pc]; decide)
                (w0BgsGuard ri.val ow lf 0) (BitVec.ofNat 64 d.pos.val) 24 0 (rowCap ri.val (rowDepth ri.val) - gDig)
                (by decide) (by omega) (loNodeC prfAns)
                (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hregT1 .x10 (by decide), hregCL .x10 (by decide), hs5_10])
                (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hregT1 .x11 (by decide), hregCL .x11 (by decide), hs5_11])
                (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hregT1 .x12 (by decide), hregCL .x12 (by decide), hs5_12])
                (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hregT1 .x13 (by decide), hregCL .x13 (by decide), hs5_13])
                (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hregT1 .x14 (by decide), hregCL .x14 (by decide), hs5_14])
                (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hregT1 .x15 (by decide), hregCL .x15 (by decide), hs5_15])
                (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hregT1 .x16 (by decide), hregCL .x16 (by decide), hs5_16])
                (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hs7_17])
              unfold chainTapIdealC; simp only [↓reduceIte]
              have hpre1 := SimRun.steps_then (((hstTo5.trans hstCL).trans hstT1).trans hstJR1) hrc1
              refine (SimRun.bind_flat hpre1 (m₂ := 45 + 27 * gDig)
                (Q := fun v (gPair : NodeC × NodeC) c2 =>
                  v.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 144) ∧
                  v.getReg .x10 = gPair.1.1 ∧ v.getReg .x11 = gPair.1.2.1.zeroExtend 64 ∧ v.getReg .x12 = quint64 gPair.1.2.2 ∧
                  (true = true → rowHasGuard ri.val = true → lf = bgsRoundLf d ri → NarrNodeC v (bgsEdgeBase ri - 1) gPair.2) ∧
                  RegsPreserved boLeafClob s v ∧ MemEqOutside (boSubWorkRanges ri true 0) s v ∧
                  (cA.add c2).steps ≤ 555 ∧ (cA.add c2).cycles ≤ 2650 ∧ (cA.add c2).blocks = 1 + rowCap ri.val (rowDepth ri.val))
                (fun s8 mid cB hPB _ => by
                  obtain ⟨cB', ⟨hs8_pc, hs8_10, hs8_11, hs8_12, hregRC1, hmemRC1, hcB_st, hcB_cyc, hcB_blk, _⟩, _, hcB_eq⟩ := hPB
                  have hs8_pc' : s8.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 111) := by rw [hs8_pc, hs7a, jal_getReg_x1, hs7_pc]; decide
                  have hreg08 : RegsPreserved boLeafClob s s8 := fun r hr => by
                    rw [hregRC1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs7a, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
                      hregT1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hregCL r (fun hm => hr (reg_mem_of_subset rfl hm)),
                      hreg05 r (fun hm => hr (reg_mem_of_subset rfl hm))]
                  have hmem08 : MemEqOutside [(0x1000, 0x1060), (BO_SP_FRAME.toNat + 136, BO_SP_FRAME.toNat + 144)] s s8 := fun a ha => by
                    have h0 := ha (0x1000, 0x1060) (by simp)
                    have h1 := ha (BO_SP_FRAME.toNat + 136, BO_SP_FRAME.toNat + 144) (by simp)
                    rw [hmemRC1 a (fun rng hrng => by simp [hashBufRange] at hrng; subst hrng; exact h0),
                      hs7a, jal_getMem, hmemT1 a (fun rng hrng => by simp at hrng; subst hrng; exact h1),
                      hmemCL a, hmem05 a (fun rng hrng => by simp [hashBufRange] at hrng; subst hrng; exact h0)]
                  have hs8_2 : s8.getReg .x2 = BO_SP_FRAME := by rw [hreg08 .x2 (by decide), hsp]
                  have hs8_m112 : s8.getMem (BO_SP_FRAME + 112#64) = BitVec.ofNat 64 (bgsEdgeBase ri) := by
                    rw [hmem08 _ (fun rng hrng => by
                      simp at hrng
                      rcases hrng with rfl | rfl
                      · right; decide
                      · left; decide)]
                    exact hm112
                  have hge1 : 1 ≤ bgsEdgeBase ri := by fin_cases ri <;> simp [rowHasGuard, bgsEdgeBase] at hrg ⊢
                  have hlt49 : bgsEdgeBase ri - 1 < 178 := by fin_cases ri <;> simp [bgsEdgeBase]
                  have heb_sub1 : BitVec.ofNat 64 (bgsEdgeBase ri) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (bgsEdgeBase ri - 1) := by
                    have : bgsEdgeBase ri = (bgsEdgeBase ri - 1) + 1 := by omega
                    conv_lhs => rw [this]
                    exact bv_add_neg_one (by omega)
                  -- `[111..123]` store `mid` to `NARR[edgeBase - 1]` and compute cap addr
                  have hstSt := symRun_reloc boSymGTapSt boIndepGTapSt (boSub 111 13 boBlkGTapSt rfl (by decide)) s8 hs8_pc'
                    (by simp only [Result.obligs, boSymGTapSt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                          hs8_2, hs8_m112, heb_sub1, show (5#64 : Word).toNat % 64 = 5 from rfl,
                          bo_narr_addr _ hlt49, bo_narr_addr8 _ hlt49, bo_narr_addr16 _ hlt49,
                          bo_narr_addr_fold8 _ hlt49, bo_narr_addr_fold16 _ hlt49, BitVec.add_zero, and_true, true_and]
                        refine ⟨?_, ?_, ?_, by decide⟩ <;> (fin_cases ri <;> decide))
                  set s9 := boSymGTapSt.res.st.toState s8 (boSymGTapSt.res.pc.eval s8 + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 111)) - 0x1000#64)) with hs9
                  have hs9_pc : s9.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 124) := by rw [hs9, SymState.toState_pc]; simp only [boSymGTapSt.res, E.eval]; decide
                  have hregSt : RegsPreserved [.x5, .x6] s8 s9 := SymState.regsPreserved (by decide) s8 _
                  have hmemSt : MemEqOutside [(ADDR_NARR.toNat + 32 * (bgsEdgeBase ri - 1), ADDR_NARR.toNat + 32 * bgsEdgeBase ri)] s8 s9 := by
                    rw [hs9]; apply SymState.memEqOutside s8 _
                    intro kv hkv a ha; have h0 := ha (ADDR_NARR.toNat + 32 * (bgsEdgeBase ri - 1), ADDR_NARR.toNat + 32 * bgsEdgeBase ri) (by simp)
                    simp only [boSymGTapSt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
                    rcases hkv with rfl | rfl | rfl <;>
                      (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hs8_2, hs8_m112, heb_sub1,
                         show (5#64 : Word).toNat % 64 = 5 from rfl, bo_narr_addr _ hlt49,
                         bo_narr_addr8 _ hlt49, bo_narr_addr16 _ hlt49,
                         bo_narr_addr_fold8 _ hlt49, bo_narr_addr_fold16 _ hlt49, BitVec.add_zero] at heq
                       have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega)
                  have hne0_8 : ADDR_NARR + BitVec.ofNat 64 (32 * (bgsEdgeBase ri - 1)) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (bgsEdgeBase ri - 1) + 8) := by
                    intro h; have := congrArg BitVec.toNat h; simp [ADDR_NARR, BitVec.toNat_add] at this; omega
                  have hne0_16 : ADDR_NARR + BitVec.ofNat 64 (32 * (bgsEdgeBase ri - 1)) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (bgsEdgeBase ri - 1) + 16) := by
                    intro h; have := congrArg BitVec.toNat h; simp [ADDR_NARR, BitVec.toNat_add] at this; omega
                  have hne8_16 : ADDR_NARR + BitVec.ofNat 64 (32 * (bgsEdgeBase ri - 1) + 8) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (bgsEdgeBase ri - 1) + 16) := by
                    intro h; have := congrArg BitVec.toNat h; simp [ADDR_NARR, BitVec.toNat_add] at this; omega
                  have hs9_narr : NarrNodeC s9 (bgsEdgeBase ri - 1) mid := by
                    refine ⟨?_, ?_, ?_⟩
                    · rw [hs9, SymState.toState_getMem]; simp only [boSymGTapSt.res, memEval, Addr.eval, E.eval, BinOp.eval,
                        hs8_2, hs8_m112, heb_sub1, show (5#64 : Word).toNat % 64 = 5 from rfl,
                        bo_narr_addr _ hlt49, bo_narr_addr8 _ hlt49, bo_narr_addr16 _ hlt49,
                        bo_narr_addr_fold8 _ hlt49, bo_narr_addr_fold16 _ hlt49, BitVec.add_zero,
                        if_neg hne0_16, if_neg hne0_8, ↓reduceIte, hs8_10]
                    · rw [hs9, SymState.toState_getMem]; simp only [boSymGTapSt.res, memEval, Addr.eval, E.eval, BinOp.eval,
                        hs8_2, hs8_m112, heb_sub1, show (5#64 : Word).toNat % 64 = 5 from rfl,
                        bo_narr_addr _ hlt49, bo_narr_addr8 _ hlt49, bo_narr_addr16 _ hlt49,
                        bo_narr_addr_fold8 _ hlt49, bo_narr_addr_fold16 _ hlt49, BitVec.add_zero,
                        if_neg hne8_16, ↓reduceIte, hs8_11]
                    · rw [hs9, SymState.toState_getMem]; simp only [boSymGTapSt.res, memEval, Addr.eval, E.eval, BinOp.eval,
                        hs8_2, hs8_m112, heb_sub1, show (5#64 : Word).toNat % 64 = 5 from rfl,
                        bo_narr_addr _ hlt49, bo_narr_addr8 _ hlt49, bo_narr_addr16 _ hlt49,
                        bo_narr_addr_fold8 _ hlt49, bo_narr_addr_fold16 _ hlt49, BitVec.add_zero, ↓reduceIte, hs8_12]
                  have hs9_5 : s9.getReg .x5 = DATA_BASE + BitVec.ofNat 64 (544 + 8 * (bgsShape ri).val + rowDepth ri.val) := by
                    rw [hs9, SymState.toState_getReg]
                    simp only [boSymGTapSt.res, RegFile.get, E.eval, BinOp.eval,
                      hreg08 .x21 (by decide), h21, hreg08 .x22 (by decide), h22,
                      show (3#64 : Word).toNat % 64 = 3 from rfl]
                    exact bo_gcap_addr ri
                  -- `[124]` LBU guard cap
                  have hfLbu2 : fetch signImage s9 = some (.base (.LBU .x7 .x5 0#12)) := by
                    rw [CodeAt.fetch_at codeAt_SG_bgs_build_owner 124 0x0002c383#32 rfl s9 hs9_pc]; rfl
                  have hstLbu2 := Steps.of_lbu hfLbu2 (by rw [hs9_5]; fin_cases ri <;> decide)
                  set s9a := (s9.setReg .x7 ((s9.getByte (s9.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s9.pc + 4#64) with hs9a
                  have hs9a_pc : s9a.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 125) := by change s9.pc + 4#64 = _; rw [hs9_pc]; decide
                  have hs9a_7 : s9a.getReg .x7 = BitVec.ofNat 64 (rowCap ri.val (rowDepth ri.val)) := by
                    have hro9 : RodataAt s9 := (hro.of_memEqOutside hmem08 (fun rng hrng => by
                      simp at hrng; rcases hrng with rfl | rfl <;> decide)).of_memEqOutside hmemSt
                      (fun rng hrng => by
                        simp at hrng; subst hrng
                        have : bgsEdgeBase ri ≤ 49 := by fin_cases ri <;> decide
                        simp [ADDR_NARR, RODATA_LO]; omega)
                    rw [hs9a, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs9_5]
                    change (s9.getByte (DATA_BASE + BitVec.ofNat 64 (544 + 8 * (bgsShape ri).val + rowDepth ri.val) + 0#64)).zeroExtend 64 = _
                    rw [BitVec.add_zero, hro9.shapeCap (bgsShape ri) ⟨rowDepth ri.val, hdepth_lt5⟩, hcap_byte]
                    exact bv_ofNat_zext8 _ (by omega)
                  -- `[125..135]` prepare second `run_chain_c(cap - gDig, gDig)`
                  have hs9a_2 : s9a.getReg .x2 = BO_SP_FRAME := by
                    rw [hs9a, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregSt .x2 (by decide), hs8_2]
                  have hs9a_8 : s9a.getReg .x8 = BitVec.ofNat 64 ri.val := by
                    rw [hs9a, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregSt .x8 (by decide), hreg08 .x8 (by decide), h8]
                  have hs9a_21 : s9a.getReg .x21 = BitVec.ofNat 64 (rowDepth ri.val) := by
                    rw [hs9a, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregSt .x21 (by decide), hreg08 .x21 (by decide), h21]
                  have hstT2 := symRun_reloc boSymGTap2 boIndepGTap2 (boSub 125 11 boBlkGTap2 rfl (by decide)) s9a hs9a_pc
                    (by simp only [Result.obligs, boSymGTap2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                          hs9a_8, hs9a_21, hs9a_2, show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
                          bo_dig_addr ri ⟨rowDepth ri.val, hdepth_lt5⟩, and_true, true_and]
                        constructor <;> (fin_cases ri <;> decide))
                  set s10 := boSymGTap2.res.st.toState s9a (boSymGTap2.res.pc.eval s9a + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 125)) - 0x1000#64)) with hs10
                  have hs10_pc : s10.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 136) := by rw [hs10, SymState.toState_pc]; simp only [boSymGTap2.res, E.eval]; decide
                  have hregT2 : RegsPreserved [.x5, .x6, .x13, .x14, .x15, .x16, .x17] s9a s10 := SymState.regsPreserved (by decide) s9a _
                  have hmemT2 : ∀ a, s10.getMem a = s9a.getMem a := SymState.memEq_of_nil boMemNilGTap2 s9a _
                  have hs9a_dig : s9a.getMem (ADDR_DIGS + BitVec.ofNat 64 (64 * ri.val + 8 * rowDepth ri.val)) = BitVec.ofNat 64 gDig := by
                    rw [hs9a, MachineState.getMem_setPC, MachineState.getMem_setReg,
                      hmemSt _ (fun rng hrng => by simp at hrng; subst hrng; left; fin_cases ri <;> decide),
                      hmem08 _ (fun rng hrng => by
                        simp at hrng
                        rcases hrng with rfl | rfl
                        · right; fin_cases ri <;> decide
                        · left; fin_cases ri <;> decide)]
                    exact decodedInMem_dig s d hdec ri (rowDepth ri.val) (by simp [hrg])
                  have hs9a_sp136 : s9a.getMem (BO_SP_FRAME + 136#64) = w0BgsGuard ri.val ow lf 0 := by
                    rw [hs9a, MachineState.getMem_setPC, MachineState.getMem_setReg,
                      hmemSt _ (fun rng hrng => by simp at hrng; subst hrng; right; simp [ADDR_NARR, BO_SP_FRAME]; omega),
                      hmemRC1 _ (fun rng hrng => by simp [hashBufRange] at hrng; subst hrng; right; decide),
                      hs7a, jal_getMem, hs7_sp136]
                  -- `[136]` JAL `run_chain_c(cap - gDig, gDig)`
                  have hfjR2 : fetch signImage s10 = some (.base (.JAL .x1 (-2752#21))) := by
                    rw [CodeAt.fetch_at codeAt_SG_bgs_build_owner 136 0xd40ff0ef#32 rfl s10 hs10_pc]; rfl
                  have hstJR2 := Steps.of_jal_ra hfjR2
                  set s10a := (s10.setReg .x1 (s10.pc + 4#64)).setPC (s10.pc + signExtend21 (-2752#21)) with hs10a
                  have hrc2 := runChainC_spec codeAt_SG_run_chain_c s10a (by change s10.pc + _ = _; rw [hs10_pc]; decide)
                    (w0BgsGuard ri.val ow lf 0) (BitVec.ofNat 64 d.pos.val) 24 (rowCap ri.val (rowDepth ri.val) - gDig) gDig
                    (by decide) (by omega) mid
                    (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hregT2 .x10 (by decide), hs9a, MachineState.getReg_setPC,
                          MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregSt .x10 (by decide), hs8_10])
                    (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hregT2 .x11 (by decide), hs9a, MachineState.getReg_setPC,
                          MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregSt .x11 (by decide), hs8_11])
                    (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hregT2 .x12 (by decide), hs9a, MachineState.getReg_setPC,
                          MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregSt .x12 (by decide), hs8_12])
                    (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hs10, SymState.toState_getReg]
                        simp only [boSymGTap2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs9a_2, hs9a_sp136])
                    (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hs10, SymState.toState_getReg]
                        simp only [boSymGTap2.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, hs9a, MachineState.getReg_setPC,
                          MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ Reg.x20), hregSt .x20 (by decide), hreg08 .x20 (by decide), h20])
                    (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hs10, SymState.toState_getReg]; simp [boSymGTap2.res, RegFile.get, E.eval])
                    (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hs10, SymState.toState_getReg]
                        simp only [boSymGTap2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
                          hs9a_8, hs9a_21, hs9a_7, show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
                          bo_dig_addr ri ⟨rowDepth ri.val, hdepth_lt5⟩, hs9a_dig]
                        exact bv_ofNat_sub hdig_le (by omega))
                    (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hs10, SymState.toState_getReg]
                        simp only [boSymGTap2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
                          hs9a_8, hs9a_21, show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
                          bo_dig_addr ri ⟨rowDepth ri.val, hdepth_lt5⟩, hs9a_dig])
                  have hpre2 := SimRun.steps_then (((hstSt.trans hstLbu2).trans hstT2).trans hstJR2) hrc2
                  refine (SimRun.bind_flat hpre2 (m₂ := 1) (fun s11 top cC hPC _ => by
                    obtain ⟨cC', ⟨hs11_pc, hs11_10, hs11_11, hs11_12, hregRC2, hmemRC2, hcC_st, hcC_cyc, hcC_blk, _⟩, _, hcC_eq⟩ := hPC
                    have hs11_pc' : s11.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 137) := by rw [hs11_pc, hs10a, jal_getReg_x1, hs10_pc]; decide
                    have hstJ := symRun_reloc boSymGTapJmp boIndepGTapJmp (boSub 137 1 boBlkGTapJmp rfl (by decide)) s11 hs11_pc'
                      (by simp [Result.obligs, boSymGTapJmp.res, Oblig.all])
                    set v := boSymGTapJmp.res.st.toState s11 (boSymGTapJmp.res.pc.eval s11 + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 137)) - 0x1000#64)) with hv
                    have hv_pc : v.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 144) := by rw [hv, SymState.toState_pc]; simp only [boSymGTapJmp.res, E.eval]; decide
                    have hregJ : ∀ r, v.getReg r = s11.getReg r := fun r => by rw [hv, SymState.toState_getReg]; cases r <;> rfl
                    have hmemJ : ∀ a, v.getMem a = s11.getMem a := SymState.memEq_of_nil boMemNilGTapJmp s11 _
                    have hmem9v : MemEqOutside hashBufRange s9 v := fun a ha => by
                      rw [hmemJ a, hmemRC2 a ha, hs10a, jal_getMem, hmemT2 a, hs9a, MachineState.getMem_setPC, MachineState.getMem_setReg]
                    refine (SimRun.of_steps_val (top, mid) hstJ).conseq (by simp [boSymGTapJmp.res]) ?_
                    rintro v' gP c0 ⟨rfl, rfl, rfl⟩ _
                    refine ⟨hv_pc, (hregJ .x10).trans hs11_10, (hregJ .x11).trans hs11_11, (hregJ .x12).trans hs11_12,
                      fun _ _ _ => ⟨by rw [hmem9v _ (fun rng hrng => by simp [hashBufRange] at hrng; subst hrng; right; simp [ADDR_NARR, BitVec.toNat_add]; omega)]; exact hs9_narr.1,
                        by rw [hmem9v _ (fun rng hrng => by simp [hashBufRange] at hrng; subst hrng; right; simp [ADDR_NARR, BitVec.toNat_add]; omega)]; exact hs9_narr.2.1,
                        by rw [hmem9v _ (fun rng hrng => by simp [hashBufRange] at hrng; subst hrng; right; simp [ADDR_NARR, BitVec.toNat_add]; omega)]; exact hs9_narr.2.2⟩,
                      fun r hr => by
                        rw [hregJ r, hregRC2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs10a,
                          jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
                          hregT2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs9a, MachineState.getReg_setPC,
                          MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by subst h; decide)),
                          hregSt r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg08 r hr],
                      fun a ha => by
                        have h0 := ha (0x1000, 0x1060) (by unfold boSubWorkRanges; simp [hrg])
                        have h1 := ha (BO_SP_FRAME.toNat + 136, BO_SP_FRAME.toNat + 144) (by unfold boSubWorkRanges; simp [hrg])
                        have h2 := ha (ADDR_NARR.toNat + 32 * (bgsEdgeBase ri - 1), ADDR_NARR.toNat + 32 * bgsEdgeBase ri) (by unfold boSubWorkRanges; simp [hrg])
                        rw [hmem9v a (fun rng hrng => by simp [hashBufRange] at hrng; subst hrng; exact h0),
                          hmemSt a (fun rng hrng => by simp at hrng; subst hrng; exact h2),
                          hmem08 a (fun rng hrng => by simp at hrng; rcases hrng with rfl | rfl <;> [exact h0; exact h1])],
                      by rw [hcA_eq, hcB_eq, hcC_eq]; simp only [ExecCost.add, boSymChkG.res, boSymPrfPre.res, boSymGCapAddr.res,
                        boSymGPrep.res, boSymGChkLf.res, boSymGTap1.res, boSymGTapSt.res, boSymGTap2.res, boSymGTapJmp.res] at hcB_st hcC_st ⊢; omega,
                      by rw [hcA_eq, hcB_eq, hcC_eq]; simp only [ExecCost.add, boSymChkG.res, boSymPrfPre.res, boSymGCapAddr.res,
                        boSymGPrep.res, boSymGChkLf.res, boSymGTap1.res, boSymGTapSt.res, boSymGTap2.res, boSymGTapJmp.res,
                        ORACLE_QUERY_RISCV_CYCLES, reqPrfBgs, qBlock1, Query.blocks] at hcB_cyc hcC_cyc ⊢; omega,
                      by rw [hcA_eq, hcB_eq, hcC_eq]; simp only [ExecCost.add, hcB_blk, hcC_blk, reqPrfBgs, qBlock1, Query.blocks]; omega⟩)).conseq
                    (by simp only [boSymGTapSt.res, boSymGTap2.res]; omega) (fun _ _ _ h _ => h))).conseq
                ?_ (fun _ _ _ h _ => by simpa using h)
              simp only [boSymGCapAddr.res, boSymGPrep.res, boSymGChkLf.res, boSymGTap1.res]; omega
            · -- `tap = true`, `lf ≠ tapLf`: jump to `[138]` full chain
              simp only [Bool.true_and, hlfEq, decide_false]
              have hne_bv : (BitVec.ofNat 64 lf != BitVec.ofNat 64 (bgsRoundLf d ri)) = true := by
                simp only [bne_iff_ne, ne_eq]
                intro h; have := congrArg BitVec.toNat h
                have htl := bgsRoundLf_lt_pow d ri
                have htl16 : bgsRoundLf d ri < 16 := lt_of_lt_of_le htl (by unfold rowDepth; split <;> decide)
                rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact hlfEq this
              have hs6_pc : s6.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 138) := by
                rw [hs6, SymState.toState_pc]; simp only [boSymGChkLf.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
                  hs5_sp, hs5_m120, hreg05 .x23 (by decide), h23, hne_bv, ↓reduceIte]; decide
              exact (hFullFrom s6 _ _ (by simp [boSymGCapAddr.res, boSymGPrep.res, boSymGChkLf.res])
                (by simp [boSymGCapAddr.res, boSymGPrep.res, boSymGChkLf.res])
                (hstTo5.trans hstCL) hs6_pc (by rw [hregCL .x7 (by decide), hs5_7])
                (by rw [hregCL .x10 (by decide), hs5_10]) (by rw [hregCL .x11 (by decide), hs5_11])
                (by rw [hregCL .x12 (by decide), hs5_12]) (by rw [hregCL .x13 (by decide), hs5_13])
                (by rw [hregCL .x14 (by decide), hs5_14]) (by rw [hregCL .x15 (by decide), hs5_15])
                (by rw [hregCL .x16 (by decide), hs5_16])
                (fun r hr => by rw [hregCL r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg05 r (fun hm => hr (reg_mem_of_subset rfl hm))])
                (fun a ha => (hmemCL a).trans (hmem05 a ha)) (by simp [hlfEq])).conseq le_rfl
                (fun _ _ _ h _ => by simpa [htap, hlfEq] using h))).conseq
        (by simp [boSymChkG.res, boSymPrfPre.res]) (fun _ _ _ h _ => by simpa [hrg] using h)
  -- Phase B: Leaf Hash (`[144..173]` -> `[174]`)
  dsimp only [ideal]; unfold bgsOwnerLeafIdeal
  refine (SimRun.bind_flat hGuard (m₂ := 80)
    (Q := fun t res c =>
      t.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 174) ∧
      t.getReg .x23 = BitVec.ofNat 64 lf ∧
      t.getReg .x24 = res.root.1 ∧
      t.getReg .x25 = res.root.2.1.zeroExtend 64 ∧
      t.getReg .x26 = quint64 res.root.2.2 ∧
      t.getReg .x27 = 0#64 ∧
      (tap = true → rowHasGuard ri.val = true → lf = bgsRoundLf d ri →
        NarrNodeC t (bgsEdgeBase ri - 1) res.guard) ∧
      RegsPreserved boLeafClob s t ∧
      MemEqOutside (boSubWorkRanges ri active 0) s t ∧
      c.steps ≤ 635 ∧ c.cycles ≤ 2950 ∧ c.blocks = bgsSubBlocks ri 0)
    (fun u gPair c1 hP1 _ => by
      obtain ⟨hupc, hu10, hu11, hu12, hunarr, hregU, hmemU, hc1_st, hc1_cyc, hc1_blk⟩ := hP1
      have hinvU : BoLoopInv u skSeed d ri ow nextBuf nextRow tap :=
        hinv.of_memEqOutside (fun r hr => hregU r (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
          hmemU hbuf (boSubWorkRanges_disj_inv ri active 0 (Nat.zero_le _) nextBuf hbuf)
      have hu23 : u.getReg .x23 = BitVec.ofNat 64 lf := by rw [hregU .x23 (by decide), h23]
      -- `[144..148]` move guard to `(a2,a3,a4)` and branch on `s0 = 11`
      have hstLP := symRun_reloc boSymLeafPre boIndepLeafPre (boSub 144 5 boBlkLeafPre rfl (by decide)) u hupc
        (by simp [Result.obligs, boSymLeafPre.res, Oblig.all])
      set u1 := boSymLeafPre.res.st.toState u (boSymLeafPre.res.pc.eval u + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 144)) - 0x1000#64)) with hu1
      have hregLP : RegsPreserved [.x5, .x12, .x13, .x14] u u1 := SymState.regsPreserved (by decide) u _
      have hmemLP : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil boMemNilLeafPre u _
      have hu1_12 : u1.getReg .x12 = gPair.1.1 := by simp [hu1, boSymLeafPre.res, RegFile.get, E.eval, hu10]
      have hu1_13 : u1.getReg .x13 = gPair.1.2.1.zeroExtend 64 := by simp [hu1, boSymLeafPre.res, RegFile.get, E.eval, hu11]
      have hu1_14 : u1.getReg .x14 = quint64 gPair.1.2.2 := by simp [hu1, boSymLeafPre.res, RegFile.get, E.eval, hu12]
      -- Load child node `(a5, a6, a7) = boLeafNext ri ow nextRow lf` into `[161]`
      have hChild : ∃ stC u2, stC ≤ 9 ∧ Steps signImage u1 stC stC u2 ∧
          u2.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 161) ∧
          u2.getReg .x12 = gPair.1.1 ∧ u2.getReg .x13 = gPair.1.2.1.zeroExtend 64 ∧ u2.getReg .x14 = quint64 gPair.1.2.2 ∧
          u2.getReg .x15 = (boLeafNext ri ow nextRow lf).1 ∧
          u2.getReg .x16 = (boLeafNext ri ow nextRow lf).2.1.zeroExtend 64 ∧
          u2.getReg .x17 = quint64 (boLeafNext ri ow nextRow lf).2.2 ∧
          RegsPreserved [.x5, .x15, .x16, .x17] u1 u2 ∧ (∀ a, u2.getMem a = u1.getMem a) := by
        by_cases hr11 : ri.val = 11
        · have hu1_pc : u1.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 158) := by
            rw [hu1, SymState.toState_pc]; simp only [boSymLeafPre.res, E.eval, CmpOp.eval, hinvU.2.1, hr11]; decide
          have hstCZ := symRun_reloc boSymChildZ boIndepChildZ (boSub 158 3 boBlkChildZ rfl (by decide)) u1 hu1_pc
            (by simp [Result.obligs, boSymChildZ.res, Oblig.all])
          set u2 := boSymChildZ.res.st.toState u1 (boSymChildZ.res.pc.eval u1 + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 158)) - 0x1000#64)) with hu2
          have hregCZ : RegsPreserved [.x15, .x16, .x17] u1 u2 := SymState.regsPreserved (by decide) u1 _
          refine ⟨3, u2, by decide, Steps.of_eq hstCZ (by simp [boSymChildZ.res]) (by simp [boSymChildZ.res]),
            by rw [hu2, SymState.toState_pc]; simp only [boSymChildZ.res, E.eval]; decide,
            (hregCZ .x12 (by decide)).trans hu1_12, (hregCZ .x13 (by decide)).trans hu1_13, (hregCZ .x14 (by decide)).trans hu1_14,
            by simp [hu2, boSymChildZ.res, RegFile.get, E.eval, boLeafNext, hr11, zeroNodeC],
            by simp [hu2, boSymChildZ.res, RegFile.get, E.eval, boLeafNext, hr11, zeroNodeC],
            by simp [hu2, boSymChildZ.res, RegFile.get, E.eval, boLeafNext, hr11, zeroNodeC, quint64],
            hregCZ.mono (fun _ h => reg_mem_of_subset rfl h), SymState.memEq_of_nil boMemNilChildZ u1 _⟩
        · have hne11 : (BitVec.ofNat 64 ri.val == 11#64) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]
            intro h; have hto := congrArg BitVec.toNat h; have hri := ri.isLt
            rw [bv_ofNat_toNat_of_lt (by omega)] at hto; exact hr11 hto
          have hu1_pc : u1.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 149) := by
            rw [hu1, SymState.toState_pc]; simp only [boSymLeafPre.res, E.eval, CmpOp.eval, hinvU.2.1, hne11, Bool.false_eq_true, ↓reduceIte]; decide
          set idx := (ow % 16) * 16 + lf
          have hidx_lt : idx < 256 := by omega
          have hand15 : BitVec.ofNat 64 ow &&& 15#64 = BitVec.ofNat 64 (ow % 16) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (15#64 : Word).toNat = 2 ^ 4 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod, bv_ofNat_toNat_of_lt (by omega)]
          have haddr0 : nextBuf + (((BitVec.ofNat 64 (ow % 16) <<< 4) + BitVec.ofNat 64 lf) <<< 5) =
              nextBuf + BitVec.ofNat 64 (32 * idx) := by
            congr 1; apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, bv_shl_ofNat_toNat (ow % 16) 4 (by decide) (by omega),
              bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
              bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; ring
          have haddr8 : nextBuf + (((BitVec.ofNat 64 (ow % 16) <<< 4) + BitVec.ofNat 64 lf) <<< 5) + 8#64 =
              nextBuf + BitVec.ofNat 64 (32 * idx + 8) := by rw [haddr0, BitVec.add_assoc, bv_ofNat_add]
          have haddr16 : nextBuf + (((BitVec.ofNat 64 (ow % 16) <<< 4) + BitVec.ofNat 64 lf) <<< 5) + 16#64 =
              nextBuf + BitVec.ofNat 64 (32 * idx + 16) := by rw [haddr0, BitVec.add_assoc, bv_ofNat_add]
          have hstCLd := symRun_reloc boSymChildLd boIndepChildLd (boSub 149 9 boBlkChildLd rfl (by decide)) u1 hu1_pc
            (by simp only [Result.obligs, boSymChildLd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                  hregLP .x9 (by decide), hinvU.2.2.1, hregLP .x18 (by decide), hinvU.2.2.2.1,
                  hregLP .x23 (by decide), hu23, hand15, show (4#64 : Word).toNat % 64 = 4 from rfl,
                  show (5#64 : Word).toNat % 64 = 5 from rfl, haddr0, haddr8, haddr16, BitVec.add_zero, and_true, true_and]
                refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;> rcases hbuf with rfl | rfl <;>
                  (simp only [ADDR_ROW_A, ADDR_ROW_B, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
          set u2 := boSymChildLd.res.st.toState u1 (boSymChildLd.res.pc.eval u1 + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 149)) - 0x1000#64)) with hu2
          have hregCLd : RegsPreserved [.x5, .x15, .x16, .x17] u1 u2 := SymState.regsPreserved (by decide) u1 _
          have hrowU := hinvU.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hr11 idx hidx_lt
          refine ⟨9, u2, le_rfl, Steps.of_eq hstCLd (by simp [boSymChildLd.res]) (by simp [boSymChildLd.res]),
            by rw [hu2, SymState.toState_pc]; simp only [boSymChildLd.res, E.eval]; decide,
            (hregCLd .x12 (by decide)).trans hu1_12, (hregCLd .x13 (by decide)).trans hu1_13, (hregCLd .x14 (by decide)).trans hu1_14,
            by rw [hu2, SymState.toState_getReg]; simp only [boSymChildLd.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
                 hregLP .x9 (by decide), hinvU.2.2.1, hregLP .x18 (by decide), hinvU.2.2.2.1, hregLP .x23 (by decide), hu23,
                 hand15, show (4#64 : Word).toNat % 64 = 4 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl,
                 haddr0, BitVec.add_zero, hmemLP, boLeafNext, hr11, ↓reduceIte]; exact hrowU.1,
            by rw [hu2, SymState.toState_getReg]; simp only [boSymChildLd.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
                 hregLP .x9 (by decide), hinvU.2.2.1, hregLP .x18 (by decide), hinvU.2.2.2.1, hregLP .x23 (by decide), hu23,
                 hand15, show (4#64 : Word).toNat % 64 = 4 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl,
                 haddr8, hmemLP, boLeafNext, hr11, ↓reduceIte]; exact hrowU.2.1,
            by rw [hu2, SymState.toState_getReg]; simp only [boSymChildLd.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
                 hregLP .x9 (by decide), hinvU.2.2.1, hregLP .x18 (by decide), hinvU.2.2.2.1, hregLP .x23 (by decide), hu23,
                 hand15, show (4#64 : Word).toNat % 64 = 4 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl,
                 haddr16, hmemLP, boLeafNext, hr11, ↓reduceIte]; exact hrowU.2.2,
            hregCLd, SymState.memEq_of_nil boMemNilChildLd u1 _⟩
      obtain ⟨stC, u2, hstC_le, hstC, hu2_pc, hu2_12, hu2_13, hu2_14, hu2_15, hu2_16, hu2_17, hregC, hmemC⟩ := hChild
      -- `[161..167]` prepare `w0BgsLeaf` + `[168]` JAL `hash_merge_c` (`0x117c`)
      have hstLH := symRun_reloc boSymLeafH boIndepLeafH (boSub 161 7 boBlkLeafH rfl (by decide)) u2 hu2_pc
        (by simp [Result.obligs, boSymLeafH.res, Oblig.all])
      set u3 := boSymLeafH.res.st.toState u2 (boSymLeafH.res.pc.eval u2 + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 161)) - 0x1000#64)) with hu3
      have hu3_pc : u3.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 168) := by rw [hu3, SymState.toState_pc]; simp only [boSymLeafH.res, E.eval]; decide
      have hregLH : RegsPreserved [.x5, .x10, .x11] u2 u3 := SymState.regsPreserved (by decide) u2 _
      have hmemLH : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil boMemNilLeafH u2 _
      have hregU3 : RegsPreserved [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] u u3 := fun r hr => by
        rw [hregLH r (fun hm => hr (reg_mem_of_subset rfl hm)), hregC r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hregLP r (fun hm => hr (reg_mem_of_subset rfl hm))]
      have hfjM : fetch signImage u3 = some (.base (.JAL .x1 (-3024#21))) := by
        rw [CodeAt.fetch_at codeAt_SG_bgs_build_owner 168 0xc30ff0ef#32 rfl u3 hu3_pc]; rfl
      have hstJM := Steps.of_jal_ra hfjM
      set u3a := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 (-3024#21)) with hu3a
      have hhm := hashMergeC_spec codeAt_SG_hash_merge_c u3a (by change u3.pc + _ = _; rw [hu3_pc]; decide)
        (w0BgsLeaf ri.val ow lf) (BitVec.ofNat 64 d.pos.val) gPair.1 (boLeafNext ri ow nextRow lf)
        (by rw [hu3a, jal_getReg_ne _ _ _ (by decide), hu3, SymState.toState_getReg]
            simp only [boSymLeafH.res, RegFile.get, E.eval, BinOp.eval,
              hregC .x8 (by decide), hregLP .x8 (by decide), hinvU.2.1,
              hregC .x9 (by decide), hregLP .x9 (by decide), hinvU.2.2.1,
              hregC .x23 (by decide), hregLP .x23 (by decide), hu23,
              show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl,
              show (20#64 : Word).toNat % 64 = 20 from rfl]
            exact w0BgsLeaf_rv64 ri ow lf how hlf16)
        (by rw [hu3a, jal_getReg_ne _ _ _ (by decide), hu3, SymState.toState_getReg]
            simp only [boSymLeafH.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero,
              hregC .x20 (by decide), hregLP .x20 (by decide), hinvU.2.2.2.2.2.1])
        (by rw [hu3a, jal_getReg_ne _ _ _ (by decide), hregLH .x12 (by decide), hu2_12])
        (by rw [hu3a, jal_getReg_ne _ _ _ (by decide), hregLH .x13 (by decide), hu2_13])
        (by rw [hu3a, jal_getReg_ne _ _ _ (by decide), hregLH .x14 (by decide), hu2_14])
        (by rw [hu3a, jal_getReg_ne _ _ _ (by decide), hregLH .x15 (by decide), hu2_15])
        (by rw [hu3a, jal_getReg_ne _ _ _ (by decide), hregLH .x16 (by decide), hu2_16])
        (by rw [hu3a, jal_getReg_ne _ _ _ (by decide), hregLH .x17 (by decide), hu2_17])
      have hpreM := SimRun.steps_then (((hstLP.trans hstC).trans hstLH).trans hstJM) hhm
      refine (SimRun.bind_flat hpreM (m₂ := 25) (fun u4 leafAns c2 hP2 _ => by
        obtain ⟨c2', ⟨hu4_pc, hm0, hm8, hm16, hm24, hregM, hmemM, rfl⟩, _, hc2_eq⟩ := hP2
        have hu4_pc' : u4.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 169) := by rw [hu4_pc, hu3a, jal_getReg_x1, hu3_pc]; decide
        -- `[169]` JAL `hout_nodec` (`0x110c`)
        have hfjH2 : fetch signImage u4 = some (.base (.JAL .x1 (-3148#21))) := by
          rw [CodeAt.fetch_at codeAt_SG_bgs_build_owner 169 0xbb4ff0ef#32 rfl u4 hu4_pc']; rfl
        have hstJH2 := Steps.of_jal_ra hfjH2
        set u4a := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 (-3148#21)) with hu4a
        obtain ⟨u5, hstH2, hu5_pc, hu5_10, hu5_11, hu5_12, hregH2, hmemH2⟩ :=
          houtNodeC_spec codeAt_SG_hout_nodec u4a (by change u4.pc + _ = _; rw [hu4_pc']; decide) leafAns hm0 hm8 hm16 hm24
        have hu5_pc' : u5.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 170) := by rw [hu5_pc, hu4a, jal_getReg_x1, hu4_pc']; decide
        -- `[170..173]` `(s8,s9,s10) = (a0,a1,a2), s11 = 0`
        have hstP := symRun_reloc boSymLeafPost boIndepLeafPost (boSub 170 4 boBlkLeafPost rfl (by decide)) u5 hu5_pc'
          (by simp [Result.obligs, boSymLeafPost.res, Oblig.all])
        set t := boSymLeafPost.res.st.toState u5 (boSymLeafPost.res.pc.eval u5 + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 170)) - 0x1000#64)) with ht
        have ht_pc : t.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 174) := by rw [ht, SymState.toState_pc]; simp only [boSymLeafPost.res, E.eval]; decide
        have hregP : RegsPreserved [.x24, .x25, .x26, .x27] u5 t := SymState.regsPreserved (by decide) u5 _
        have hmemP : ∀ a, t.getMem a = u5.getMem a := SymState.memEq_of_nil boMemNilLeafPost u5 _
        have hmemUt : MemEqOutside hashBufRange u t := fun a ha => by
          rw [hmemP a, hmemH2 a, hu4a, jal_getMem, hmemM a ha, hu3a, jal_getMem, hmemLH a, hmemC a, hmemLP a]
        have hregUt : RegsPreserved boLeafClob u t := fun r hr => by
          rw [hregP r (fun hm => hr (reg_mem_of_subset rfl hm)), hregH2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hu4a, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
            hregM r (fun hm => hr (reg_mem_of_subset rfl hm)), hu3a, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
            hregU3 r (fun hm => hr (reg_mem_of_subset rfl hm))]
        refine (SimRun.of_steps_val ({ root := loNodeC leafAns, guard := gPair.2, edges := fun _ => zeroNodeC } : BgsOwnerRes)
          ((hstJH2.trans hstH2).trans hstP)).conseq (by simp only [boSymLeafPost.res]; decide) ?_
        rintro t' res c0 ⟨rfl, rfl, rfl⟩ _
        refine ⟨ht_pc, (hregUt .x23 (by decide)).trans hu23,
          by simp [ht, boSymLeafPost.res, RegFile.get, E.eval, hu5_10],
          by simp [ht, boSymLeafPost.res, RegFile.get, E.eval, hu5_11],
          by simp [ht, boSymLeafPost.res, RegFile.get, E.eval, hu5_12],
          by simp [ht, boSymLeafPost.res, RegFile.get, E.eval],
          fun htap hrg hlfEq => by
            have hn := hunarr htap hrg hlfEq
            have heb49 : bgsEdgeBase ri ≤ 49 := by fin_cases ri <;> decide
            have hdisj : ∀ off : Nat, off < 24 →
                t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (bgsEdgeBase ri - 1) + off)) =
                  u.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (bgsEdgeBase ri - 1) + off)) := fun off hoff =>
              hmemUt _ (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; right; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
            exact ⟨(hdisj 0 (by decide)).trans hn.1, (hdisj 8 (by decide)).trans hn.2.1, (hdisj 16 (by decide)).trans hn.2.2⟩,
          hregU.trans hregUt (fun _ h => h) (fun _ h => h),
          fun a ha => by
            have h0 := ha (0x1000, 0x1060) (by unfold boSubWorkRanges; cases active <;> simp)
            rw [hmemUt a (fun rng hrng => by simp [hashBufRange] at hrng; subst hrng; exact h0), hmemU a ha],
          by rw [hc2_eq]; simp only [ExecCost.add, boSymLeafPre.res, boSymLeafH.res, boSymLeafPost.res] at hc1_st ⊢; omega,
          by rw [hc2_eq]; simp only [ExecCost.add, boSymLeafPre.res, boSymLeafH.res, boSymLeafPost.res, ORACLE_QUERY_RISCV_CYCLES] at hc1_cyc ⊢; omega,
          by rw [hc2_eq]; simp only [ExecCost.add, hc1_blk, bgsSubBlocks]⟩)).conseq
        (by simp [boSymLeafPre.res, boSymLeafH.res]; omega) (fun _ _ _ h _ => h))).conseq
    (by decide) (fun _ _ _ h _ => h)

/-! ### Section 4: Edge Chain + Optional Tap (`[174..248]` -> `[249]` or `[257]`) -/

private theorem bo_edge_spec (skSeed : Node) (d : HMsgDecoded) (ri : Fin 12)
    (ow lf k idx : Nat) (how : ow < 256) (hlf : lf < 2 ^ rowDepth ri.val)
    (hk : k < rowDepth ri.val) (hidx : idx = lf / 2 ^ k)
    (nextBuf : Word) (_hbuf : nextBuf = ADDR_ROW_A ∨ nextBuf = ADDR_ROW_B)
    (nextRow : Nat → NodeC) (tap : Bool) (cur : NodeC) (s : MachineState)
    (hpc : s.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 174))
    (h23 : s.getReg .x23 = BitVec.ofNat 64 lf)
    (h24 : s.getReg .x24 = cur.1) (h25 : s.getReg .x25 = cur.2.1.zeroExtend 64)
    (h26 : s.getReg .x26 = quint64 cur.2.2) (h27 : s.getReg .x27 = BitVec.ofNat 64 k)
    (hinv : BoLoopInv s skSeed d ri ow nextBuf nextRow tap) :
    let dep := rowDepth ri.val - 1 - k
    let eDig := bgsRoundDig d ri dep
    let doTap := tap && decide (idx = (bgsRoundLf d ri / 2 ^ k) ^^^ 1)
    let ideal := chainTapIdealC (w0BgsEdge ri.val ow dep idx 0) (BitVec.ofNat 64 d.pos.val) 28
      (rowCap ri.val dep) eDig cur doTap
    SimRun signImage s ideal 420
      (fun t ePair c =>
        t.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * (if idx % 2 = 0 then 249 else 257)) ∧
        t.getReg .x23 = BitVec.ofNat 64 lf ∧
        t.getReg .x24 = ePair.1.1 ∧
        t.getReg .x25 = ePair.1.2.1.zeroExtend 64 ∧
        t.getReg .x26 = quint64 ePair.1.2.2 ∧
        t.getReg .x27 = BitVec.ofNat 64 k ∧
        t.getReg .x31 = BitVec.ofNat 64 idx ∧
        (doTap = true → NarrNodeC t (bgsEdgeBase ri + dep) ePair.2) ∧
        RegsPreserved boEdgeClob s t ∧
        MemEqOutside (if doTap then
          [(ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + dep), ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + dep + 1)),
           (0x1000, 0x1060), (BO_SP_FRAME.toNat + 136, BO_SP_FRAME.toNat + 144)]
        else [(0x1000, 0x1060)]) s t ∧
        c.steps ≤ 420 ∧
        c.cycles ≤ 2100 ∧
        c.blocks = rowCap ri.val dep) := by
  intro dep eDig doTap ideal
  have hlf16 : lf < 16 := lt_of_lt_of_le hlf (by unfold rowDepth; split <;> decide)
  have hidx16 : idx < 16 := by rw [hidx]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hlf16
  have hk4 : k < 4 := by unfold rowDepth at hk; by_cases h11 : ri.val = 11 <;> simp [h11] at hk <;> omega
  have hdep_lt_d : dep < rowDepth ri.val := by dsimp only [dep]; omega
  have hdep_lt4 : dep < 4 := by dsimp only [dep]; unfold rowDepth at hk ⊢; by_cases h11 : ri.val = 11 <;> simp [h11] at hk ⊢ <;> omega
  have hdep_lt5 : dep < 5 := by omega
  have hcap_le : rowCap ri.val dep ≤ 11 := by
    fin_cases ri <;>
      (have : dep = 0 ∨ dep = 1 ∨ dep = 2 ∨ dep = 3 := by omega
       rcases this with h | h | h | h <;> (simp [h, rowCap, rowDepth, capList0, capListGL, capListG, capListL] at hdep_lt_d ⊢; try omega))
  have hdig_le : eDig ≤ rowCap ri.val dep :=
    bgsRoundDig_le_cap d ri dep (by dsimp only [dep]; split <;> omega)
  have hcap_byte : shapeCapByte (bgsShape ri) ⟨dep, hdep_lt5⟩ = rowCap ri.val dep :=
    shapeCapByte_eq_rowCap ri ⟨dep, hdep_lt5⟩ (by dsimp only [dep]; split <;> omega)
  have hsp := hinv.1; have h8 := hinv.2.1; have h9 := hinv.2.2.1
  have h19 := hinv.2.2.2.2.1; have h20 := hinv.2.2.2.2.2.1
  have h21 := hinv.2.2.2.2.2.2.1; have h22 := hinv.2.2.2.2.2.2.2.1
  have hm112 := hinv.2.2.2.2.2.2.2.2.2.1; have hm120 := hinv.2.2.2.2.2.2.2.2.2.2.1
  have hro := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hdec := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdep_bv : BitVec.ofNat 64 (rowDepth ri.val) + 0xffffffffffffffff#64 - BitVec.ofNat 64 k = BitVec.ofNat 64 dep := by
    have h1 : rowDepth ri.val = (rowDepth ri.val - 1) + 1 := by unfold rowDepth; split <;> decide
    have h2 : BitVec.ofNat 64 (rowDepth ri.val) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (rowDepth ri.val - 1) := by
      conv_lhs => rw [h1]
      exact bv_add_neg_one (by unfold rowDepth; split <;> decide)
    rw [h2, bv_ofNat_sub (by omega) (by unfold rowDepth; split <;> decide)]
  have hshk : (BitVec.ofNat 64 k).toNat % 64 = k := by rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hidx_bv : BitVec.ofNat 64 lf >>> k = BitVec.ofNat 64 idx := by
    apply BitVec.eq_of_toNat_eq; rw [bv_shr_ofNat_toNat lf k (by omega), bv_ofNat_toNat_of_lt (by omega), hidx]
  -- `[174..181]` compute `t5 = dep`, `t6 = idx`, `t0 = SHAPE_META[shape][dep]`
  have hstCA := symRun_reloc boSymECapAddr boIndepECapAddr (boSub 174 8 boBlkECapAddr rfl (by decide)) s hpc
    (by simp [Result.obligs, boSymECapAddr.res, Oblig.all])
  set s1 := boSymECapAddr.res.st.toState s (boSymECapAddr.res.pc.eval s + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 174)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 182) := by rw [hs1, SymState.toState_pc]; simp only [boSymECapAddr.res, E.eval]; decide
  have hregCA : RegsPreserved [.x5, .x6, .x30, .x31] s s1 := SymState.regsPreserved (by decide) s _
  have hmemCA : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil boMemNilECapAddr s _
  have hs1_30 : s1.getReg .x30 = BitVec.ofNat 64 dep := by
    rw [hs1, SymState.toState_getReg]; simp only [boSymECapAddr.res, RegFile.get, E.eval, BinOp.eval, h21, h27]; exact hdep_bv
  have hs1_31 : s1.getReg .x31 = BitVec.ofNat 64 idx := by
    rw [hs1, SymState.toState_getReg]; simp only [boSymECapAddr.res, RegFile.get, E.eval, BinOp.eval, h23, h27, hshk]; exact hidx_bv
  have hs1_5 : s1.getReg .x5 = DATA_BASE + BitVec.ofNat 64 (544 + 8 * (bgsShape ri).val + dep) := by
    rw [hs1, SymState.toState_getReg]
    simp only [boSymECapAddr.res, RegFile.get, E.eval, BinOp.eval, h21, h22, h27, hdep_bv,
      show (3#64 : Word).toNat % 64 = 3 from rfl]
    exact bo_ecap_addr ri ⟨dep, hdep_lt4⟩
  -- `[182]` LBU `t2 = rowCap ri dep`
  have hfLbu1 : fetch signImage s1 = some (.base (.LBU .x7 .x5 0#12)) := by
    rw [CodeAt.fetch_at codeAt_SG_bgs_build_owner 182 0x0002c383#32 rfl s1 hs1_pc]; rfl
  have hstLbu1 := Steps.of_lbu hfLbu1 (by
    rw [hs1_5]
    rcases (by omega : dep = 0 ∨ dep = 1 ∨ dep = 2 ∨ dep = 3) with hdep | hdep | hdep | hdep <;>
      rw [hdep] <;> fin_cases ri <;> decide)
  set s1a := (s1.setReg .x7 ((s1.getByte (s1.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64) with hs1a
  have hs1a_pc : s1a.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 183) := by change s1.pc + 4#64 = _; rw [hs1_pc]; decide
  have hs1a_7 : s1a.getReg .x7 = BitVec.ofNat 64 (rowCap ri.val dep) := by
    rw [hs1a, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1_5]
    change (s1.getByte (DATA_BASE + BitVec.ofNat 64 (544 + 8 * (bgsShape ri).val + dep) + 0#64)).zeroExtend 64 = _
    rw [BitVec.add_zero, (rodataAt_of_memEq hro hmemCA).shapeCap (bgsShape ri) ⟨dep, hdep_lt5⟩, hcap_byte]
    exact bv_ofNat_zext8 _ (by omega)
  -- `[183..197]` prepare `a0..a6` and branch on `s3 = 0`
  have hstEP := symRun_reloc boSymEPrep boIndepEPrep (boSub 183 15 boBlkEPrep rfl (by decide)) s1a hs1a_pc
    (by simp [Result.obligs, boSymEPrep.res, Oblig.all])
  set s2 := boSymEPrep.res.st.toState s1a (boSymEPrep.res.pc.eval s1a + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 183)) - 0x1000#64)) with hs2
  have hregEP : RegsPreserved [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16] s1a s2 := SymState.regsPreserved (by decide) s1a _
  have hmemEP : ∀ a, s2.getMem a = s1a.getMem a := SymState.memEq_of_nil boMemNilEPrep s1a _
  have hmem02 : ∀ a, s2.getMem a = s.getMem a := fun a => by rw [hmemEP, hs1a, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemCA]
  have hreg02 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x30, .x31] s s2 := fun r hr => by
    rw [hregEP r (fun hm => hr (reg_mem_of_subset rfl hm)), hs1a, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h])), hregCA r (fun hm => hr (reg_mem_of_subset rfl hm))]
  have hs2_7 : s2.getReg .x7 = BitVec.ofNat 64 (rowCap ri.val dep) := by rw [hregEP .x7 (by decide), hs1a_7]
  have hs2_10 : s2.getReg .x10 = cur.1 := by
    rw [hs2, SymState.toState_getReg]; simp [boSymEPrep.res, RegFile.get, E.eval, hs1a, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ Reg.x24), hregCA .x24 (by decide), h24]
  have hs2_11 : s2.getReg .x11 = cur.2.1.zeroExtend 64 := by
    rw [hs2, SymState.toState_getReg]; simp [boSymEPrep.res, RegFile.get, E.eval, hs1a, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ Reg.x25), hregCA .x25 (by decide), h25]
  have hs2_12 : s2.getReg .x12 = quint64 cur.2.2 := by
    rw [hs2, SymState.toState_getReg]; simp [boSymEPrep.res, RegFile.get, E.eval, hs1a, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ Reg.x26), hregCA .x26 (by decide), h26]
  have hs2_13 : s2.getReg .x13 = w0BgsEdge ri.val ow dep idx 0 := by
    rw [hs2, SymState.toState_getReg]
    simp only [boSymEPrep.res, RegFile.get, E.eval, BinOp.eval, hs1a, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ Reg.x8),
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ Reg.x9),
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ Reg.x30),
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ Reg.x31),
      hregCA .x8 (by decide), h8, hregCA .x9 (by decide), h9, hs1_30, hs1_31,
      show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl,
      show (20#64 : Word).toNat % 64 = 20 from rfl, show (23#64 : Word).toNat % 64 = 23 from rfl]
    exact w0BgsEdge_rv64 ri ow dep idx how (by omega) (by omega)
  have hs2_14 : s2.getReg .x14 = BitVec.ofNat 64 d.pos.val := by
    rw [hs2, SymState.toState_getReg]; simp [boSymEPrep.res, RegFile.get, E.eval, hs1a, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ Reg.x20), hregCA .x20 (by decide), h20]
  have hs2_15 : s2.getReg .x15 = 28#64 := by simp [hs2, boSymEPrep.res, RegFile.get, E.eval]
  have hs2_16 : s2.getReg .x16 = 0#64 := by simp [hs2, boSymEPrep.res, RegFile.get, E.eval]
  have hs2_30 : s2.getReg .x30 = BitVec.ofNat 64 dep := by
    rw [hregEP .x30 (by decide), hs1a, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_30]
  have hs2_31 : s2.getReg .x31 = BitVec.ofNat 64 idx := by
    rw [hregEP .x31 (by decide), hs1a, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_31]
  -- Helper: finish `[243..248]` (`boSymEPost`) from `[243]`
  have hPost : ∀ (v : MachineState) (eRes : NodeC),
      v.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 243) →
      v.getReg .x10 = eRes.1 → v.getReg .x11 = eRes.2.1.zeroExtend 64 → v.getReg .x12 = quint64 eRes.2.2 →
      v.getReg .x23 = BitVec.ofNat 64 lf → v.getReg .x27 = BitVec.ofNat 64 k →
      ∃ t, Steps signImage v 6 6 t ∧
        t.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * (if idx % 2 = 0 then 249 else 257)) ∧
        t.getReg .x24 = eRes.1 ∧ t.getReg .x25 = eRes.2.1.zeroExtend 64 ∧ t.getReg .x26 = quint64 eRes.2.2 ∧
        t.getReg .x31 = BitVec.ofNat 64 idx ∧
        RegsPreserved [.x5, .x24, .x25, .x26, .x31] v t ∧ (∀ a, t.getMem a = v.getMem a) := fun v eRes hvpc hv10 hv11 hv12 hv23 hv27 => by
    have hstP := symRun_reloc boSymEPost boIndepEPost (boSub 243 6 boBlkEPost rfl (by decide)) v hvpc
      (by simp [Result.obligs, boSymEPost.res, Oblig.all])
    set t := boSymEPost.res.st.toState v (boSymEPost.res.pc.eval v + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 243)) - 0x1000#64)) with ht
    have hand1 : (BitVec.ofNat 64 idx &&& 1#64) = BitVec.ofNat 64 (idx % 2) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl,
        Nat.and_one_is_mod, bv_ofNat_toNat_of_lt (by omega)]
    have ht_pc : t.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * (if idx % 2 = 0 then 249 else 257)) := by
      rw [ht, SymState.toState_pc]
      simp only [boSymEPost.res, E.eval, BinOp.eval, CmpOp.eval, bne, hv23, hv27, hshk, hidx_bv, hand1]
      rcases Nat.mod_two_eq_zero_or_one idx with h | h <;> (simp only [h]; decide)
    refine ⟨t, Steps.of_eq hstP (by simp [boSymEPost.res]) (by simp [boSymEPost.res]), ht_pc,
      by simp [ht, boSymEPost.res, RegFile.get, E.eval, hv10],
      by simp [ht, boSymEPost.res, RegFile.get, E.eval, hv11],
      by simp [ht, boSymEPost.res, RegFile.get, E.eval, hv12],
      by rw [ht, SymState.toState_getReg]; simp only [boSymEPost.res, RegFile.get, E.eval, BinOp.eval, hv23, hv27, hshk, hidx_bv],
      SymState.regsPreserved (by decide) v _, SymState.memEq_of_nil boMemNilEPost v _⟩
  -- Helper: non-tapped branch from `[241]` (`bo_edge_full`)
  have hFullFrom : ∀ (u : MachineState) (stPre : Nat),
      stPre ≤ 30 → Steps signImage s stPre stPre u →
      u.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 241) →
      u.getReg .x7 = BitVec.ofNat 64 (rowCap ri.val dep) →
      u.getReg .x10 = cur.1 → u.getReg .x11 = cur.2.1.zeroExtend 64 → u.getReg .x12 = quint64 cur.2.2 →
      u.getReg .x13 = w0BgsEdge ri.val ow dep idx 0 → u.getReg .x14 = BitVec.ofNat 64 d.pos.val →
      u.getReg .x15 = 28#64 → u.getReg .x16 = 0#64 →
      RegsPreserved boEdgeClob s u → (∀ a, u.getMem a = s.getMem a) →
      doTap = false →
      SimRun signImage s ideal 420
        (fun t ePair c =>
          t.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * (if idx % 2 = 0 then 249 else 257)) ∧
          t.getReg .x23 = BitVec.ofNat 64 lf ∧ t.getReg .x24 = ePair.1.1 ∧
          t.getReg .x25 = ePair.1.2.1.zeroExtend 64 ∧ t.getReg .x26 = quint64 ePair.1.2.2 ∧
          t.getReg .x27 = BitVec.ofNat 64 k ∧ t.getReg .x31 = BitVec.ofNat 64 idx ∧
          (doTap = true → NarrNodeC t (bgsEdgeBase ri + dep) ePair.2) ∧
          RegsPreserved boEdgeClob s t ∧
          MemEqOutside (if doTap then
            [(ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + dep), ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + dep + 1)),
             (0x1000, 0x1060), (BO_SP_FRAME.toNat + 136, BO_SP_FRAME.toNat + 144)]
          else [(0x1000, 0x1060)]) s t ∧
          c.steps ≤ 420 ∧ c.cycles ≤ 2100 ∧ c.blocks = rowCap ri.val dep) := by
    intro u stPre hstP hstU hupc hu7 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hregU hmemU hdt
    have hstEF := symRun_reloc boSymEFull boIndepEFull (boSub 241 1 boBlkEFull rfl (by decide)) u hupc
      (by simp [Result.obligs, boSymEFull.res, Oblig.all])
    set u1 := boSymEFull.res.st.toState u (boSymEFull.res.pc.eval u + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 241)) - 0x1000#64)) with hu1
    have hu1_pc : u1.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 242) := by rw [hu1, SymState.toState_pc]; simp only [boSymEFull.res, E.eval]; decide
    have hregEF : RegsPreserved [.x17] u u1 := SymState.regsPreserved (by decide) u _
    have hmemEF : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil boMemNilEFull u _
    have hfjR : fetch signImage u1 = some (.base (.JAL .x1 (-3176#21))) := by
      rw [CodeAt.fetch_at codeAt_SG_bgs_build_owner 242 0xb98ff0ef#32 rfl u1 hu1_pc]; rfl
    have hstJR := Steps.of_jal_ra hfjR
    set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 (-3176#21)) with hu2
    have hrc := runChainC_spec codeAt_SG_run_chain_c u2 (by change u1.pc + _ = _; rw [hu1_pc]; decide)
      (w0BgsEdge ri.val ow dep idx 0) (BitVec.ofNat 64 d.pos.val) 28 0 (rowCap ri.val dep)
      (by decide) (by omega) cur
      (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hregEF .x10 (by decide), hu10])
      (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hregEF .x11 (by decide), hu11])
      (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hregEF .x12 (by decide), hu12])
      (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hregEF .x13 (by decide), hu13])
      (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hregEF .x14 (by decide), hu14])
      (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hregEF .x15 (by decide), hu15])
      (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hregEF .x16 (by decide), hu16])
      (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hu1, SymState.toState_getReg]; simp [boSymEFull.res, RegFile.get, E.eval, hu7])
    dsimp only [ideal]; unfold chainTapIdealC; simp only [hdt, Bool.false_eq_true, ↓reduceIte]
    refine (SimRun.bind_flat (SimRun.steps_then ((hstU.trans hstEF).trans hstJR) hrc) (m₂ := 6) (fun u3 top c1 hP1 _ => by
      obtain ⟨c1', ⟨hu3_pc, hu3_10, hu3_11, hu3_12, hregRC, hmemRC, hc1_st, hc1_cyc, hc1_blk, _⟩, _, hc1_eq⟩ := hP1
      have hu3_pc' : u3.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 243) := by rw [hu3_pc, hu2, jal_getReg_x1, hu1_pc]; decide
      have hreg03 : RegsPreserved boEdgeClob s u3 := fun r hr => by
        rw [hregRC r (fun hm => hr (reg_mem_of_subset rfl hm)), hu2, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
          hregEF r (fun hm => hr (reg_mem_of_subset rfl hm)), hregU r hr]
      obtain ⟨t, hstP, htpc, ht24, ht25, ht26, ht31, hregP, hmemP⟩ :=
        hPost u3 top hu3_pc' hu3_10 hu3_11 hu3_12 ((hreg03 .x23 (by decide)).trans h23) ((hreg03 .x27 (by decide)).trans h27)
      refine (SimRun.of_steps_val (top, zeroNodeC) hstP).conseq le_rfl ?_
      rintro t' eP c0 ⟨rfl, rfl, rfl⟩ _
      exact ⟨htpc, (hregP .x23 (by decide)).trans ((hreg03 .x23 (by decide)).trans h23), ht24, ht25, ht26,
        (hregP .x27 (by decide)).trans ((hreg03 .x27 (by decide)).trans h27),
        ht31, fun h => by simp [hdt] at h,
        fun r hr => (hregP r (fun hm => hr (reg_mem_of_subset rfl hm))).trans (hreg03 r hr),
        fun a ha => by rw [hmemP a, hmemRC a (by simpa [hashBufRange] using ha), hu2, jal_getMem, hmemEF a, hmemU a],
        by rw [hc1_eq]; simp only [ExecCost.add, boSymEFull.res] at hc1_st ⊢; omega,
        by rw [hc1_eq]; simp only [ExecCost.add, boSymEFull.res, ORACLE_QUERY_RISCV_CYCLES] at hc1_cyc ⊢; omega,
        by rw [hc1_eq]; simp only [ExecCost.add, hc1_blk]; omega⟩)).conseq
      (by simp [boSymEFull.res]; omega) (fun _ _ _ h _ => h)
  have hstTo2 := (hstCA.trans hstLbu1).trans hstEP
  cases htap : tap with
  | false =>
    have hs2_pc : s2.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 241) := by
      rw [hs2, SymState.toState_pc]; simp only [boSymEPrep.res, E.eval, CmpOp.eval, hs1a, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ Reg.x19), hregCA .x19 (by decide), h19, htap, Bool.false_eq_true, ↓reduceIte]; decide
    exact hFullFrom s2 _ (by simp [boSymECapAddr.res, boSymEPrep.res]) hstTo2 hs2_pc
      hs2_7 hs2_10 hs2_11 hs2_12 hs2_13 hs2_14 hs2_15 hs2_16
      (hreg02.mono (fun _ h => reg_mem_of_subset rfl h)) hmem02 (by simp [doTap, htap])
  | true =>
    have hs2_pc : s2.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 198) := by
      rw [hs2, SymState.toState_pc]; simp only [boSymEPrep.res, E.eval, CmpOp.eval, hs1a, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ Reg.x19), hregCA .x19 (by decide), h19, htap, ↓reduceIte]; decide
    have hs2_sp : s2.getReg .x2 = BO_SP_FRAME := by rw [hreg02 .x2 (by decide), hsp]
    have hstCS := symRun_reloc boSymEChkSib boIndepEChkSib (boSub 198 4 boBlkEChkSib rfl (by decide)) s2 hs2_pc
      (by simp only [Result.obligs, boSymEChkSib.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_sp]; decide)
    set s3 := boSymEChkSib.res.st.toState s2 (boSymEChkSib.res.pc.eval s2 + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 198)) - 0x1000#64)) with hs3
    have hregCS : RegsPreserved [.x5] s2 s3 := SymState.regsPreserved (by decide) s2 _
    have hmemCS : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil boMemNilEChkSib s2 _
    have hsib_bv : (BitVec.ofNat 64 (bgsRoundLf d ri) >>> k) ^^^ 1#64 = BitVec.ofNat 64 ((bgsRoundLf d ri / 2 ^ k) ^^^ 1) := by
      have htl := bgsRoundLf_lt_pow d ri
      have htl16 : bgsRoundLf d ri < 16 := lt_of_lt_of_le htl (by unfold rowDepth; split <;> decide)
      have hdiv16 : bgsRoundLf d ri / 2 ^ k < 16 := lt_of_le_of_lt (Nat.div_le_self _ _) htl16
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_xor, bv_shr_ofNat_toNat _ k (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have hxor_lt : (bgsRoundLf d ri / 2 ^ k) ^^^ 1 < 2 ^ 64 := lt_of_lt_of_le (Nat.xor_lt_two_pow (n := 4) hdiv16 (by decide)) (by decide)
      rw [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt hxor_lt]
    by_cases hsibEq : idx = (bgsRoundLf d ri / 2 ^ k) ^^^ 1
    · -- Tapped edge branch (`[202..240]`)
      have hdt : doTap = true := by simp [doTap, htap, hsibEq]
      have hs3_pc : s3.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 202) := by
        rw [hs3, SymState.toState_pc]
        simp only [boSymEChkSib.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, bne,
          hs2_sp, hmem02, hm120, hreg02 .x27 (by decide), h27, hshk, hsib_bv, hs2_31, hsibEq,
          beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; decide
      have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 ri.val := by rw [hregCS .x8 (by decide), hreg02 .x8 (by decide), h8]
      have hs3_30 : s3.getReg .x30 = BitVec.ofNat 64 dep := by rw [hregCS .x30 (by decide), hs2_30]
      have hs3_2 : s3.getReg .x2 = BO_SP_FRAME := by rw [hregCS .x2 (by decide), hs2_sp]
      have hstT1 := symRun_reloc boSymETap1 boIndepETap1 (boSub 202 9 boBlkETap1 rfl (by decide)) s3 hs3_pc
        (by simp only [Result.obligs, boSymETap1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hs3_8, hs3_30, hs3_2, show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
              bo_dig_addr ri ⟨dep, hdep_lt5⟩, and_true, true_and]
            constructor
            · decide
            · apply accessValid_of_nat <;> (simp only [ADDR_DIGS, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; have := ri.isLt; omega))
      set s4 := boSymETap1.res.st.toState s3 (boSymETap1.res.pc.eval s3 + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 202)) - 0x1000#64)) with hs4
      have hs4_pc : s4.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 211) := by rw [hs4, SymState.toState_pc]; simp only [boSymETap1.res, E.eval]; decide
      have hregT1 : RegsPreserved [.x5, .x6, .x17, .x28] s3 s4 := SymState.regsPreserved (by decide) s3 _
      have hmemT1 : MemEqOutside [(BO_SP_FRAME.toNat + 136, BO_SP_FRAME.toNat + 144)] s3 s4 := by
        rw [hs4]; apply SymState.memEqOutside s3 _
        intro kv hkv a ha; have h0 := ha (BO_SP_FRAME.toNat + 136, BO_SP_FRAME.toNat + 144) (by simp)
        simp only [boSymETap1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; simp only [Addr.eval, E.eval, hs3_2] at heq
        have := congrArg BitVec.toNat heq; simp only [BO_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
      have hs3_dig : s3.getMem (ADDR_DIGS + BitVec.ofNat 64 (64 * ri.val + 8 * dep)) = BitVec.ofNat 64 eDig := by
        rw [hmemCS, hmem02]; exact decodedInMem_dig s d hdec ri dep (by dsimp only [dep]; split <;> omega)
      have hs4_17 : s4.getReg .x17 = BitVec.ofNat 64 (rowCap ri.val dep - eDig) := by
        rw [hs4, SymState.toState_getReg]
        simp only [boSymETap1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs3_8, hs3_30, hregCS .x7 (by decide), hs2_7,
          show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
          bo_dig_addr ri ⟨dep, hdep_lt5⟩, hs3_dig]
        exact bv_ofNat_sub hdig_le (by omega)
      have hs4_sp136 : s4.getMem (BO_SP_FRAME + 136#64) = w0BgsEdge ri.val ow dep idx 0 := by
        rw [hs4, SymState.toState_getMem]
        simp only [boSymETap1.res, memEval, Addr.eval, E.eval, hs3_2, ↓reduceIte, hregCS .x13 (by decide), hs2_13]
      -- `[211]` JAL `run_chain_c(0, cap - eDig)`
      have hfjR1 : fetch signImage s4 = some (.base (.JAL .x1 (-3052#21))) := by
        rw [CodeAt.fetch_at codeAt_SG_bgs_build_owner 211 0xc14ff0ef#32 rfl s4 hs4_pc]; rfl
      have hstJR1 := Steps.of_jal_ra hfjR1
      set s4a := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 (-3052#21)) with hs4a
      have hrc1 := runChainC_spec codeAt_SG_run_chain_c s4a (by change s4.pc + _ = _; rw [hs4_pc]; decide)
        (w0BgsEdge ri.val ow dep idx 0) (BitVec.ofNat 64 d.pos.val) 28 0 (rowCap ri.val dep - eDig)
        (by decide) (by omega) cur
        (by rw [hs4a, jal_getReg_ne _ _ _ (by decide), hregT1 .x10 (by decide), hregCS .x10 (by decide), hs2_10])
        (by rw [hs4a, jal_getReg_ne _ _ _ (by decide), hregT1 .x11 (by decide), hregCS .x11 (by decide), hs2_11])
        (by rw [hs4a, jal_getReg_ne _ _ _ (by decide), hregT1 .x12 (by decide), hregCS .x12 (by decide), hs2_12])
        (by rw [hs4a, jal_getReg_ne _ _ _ (by decide), hregT1 .x13 (by decide), hregCS .x13 (by decide), hs2_13])
        (by rw [hs4a, jal_getReg_ne _ _ _ (by decide), hregT1 .x14 (by decide), hregCS .x14 (by decide), hs2_14])
        (by rw [hs4a, jal_getReg_ne _ _ _ (by decide), hregT1 .x15 (by decide), hregCS .x15 (by decide), hs2_15])
        (by rw [hs4a, jal_getReg_ne _ _ _ (by decide), hregT1 .x16 (by decide), hregCS .x16 (by decide), hs2_16])
        (by rw [hs4a, jal_getReg_ne _ _ _ (by decide), hs4_17])
      dsimp only [ideal]; unfold chainTapIdealC; simp only [hdt, ↓reduceIte]
      have hpre1 := SimRun.steps_then (((hstTo2.trans hstCS).trans hstT1).trans hstJR1) hrc1
      refine (SimRun.bind_flat hpre1 (m₂ := 55 + 27 * eDig)
        (Q := fun t (ePair : NodeC × NodeC) c =>
          t.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * (if idx % 2 = 0 then 249 else 257)) ∧
          t.getReg .x23 = BitVec.ofNat 64 lf ∧ t.getReg .x24 = ePair.1.1 ∧
          t.getReg .x25 = ePair.1.2.1.zeroExtend 64 ∧ t.getReg .x26 = quint64 ePair.1.2.2 ∧
          t.getReg .x27 = BitVec.ofNat 64 k ∧ t.getReg .x31 = BitVec.ofNat 64 idx ∧
          (true = true → NarrNodeC t (bgsEdgeBase ri + dep) ePair.2) ∧
          RegsPreserved boEdgeClob s t ∧
          MemEqOutside [(ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + dep), ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + dep + 1)),
                        (0x1000, 0x1060), (BO_SP_FRAME.toNat + 136, BO_SP_FRAME.toNat + 144)] s t ∧
          c.steps ≤ 420 ∧ c.cycles ≤ 2100 ∧ c.blocks = rowCap ri.val dep)
        (fun s5 mid c1 hP1 _ => by
          obtain ⟨c1', ⟨hs5_pc, hs5_10, hs5_11, hs5_12, hregRC1, hmemRC1, hc1_st, hc1_cyc, hc1_blk, _⟩, _, hc1_eq⟩ := hP1
          have hs5_pc' : s5.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 212) := by rw [hs5_pc, hs4a, jal_getReg_x1, hs4_pc]; decide
          have hreg05 : RegsPreserved boEdgeClob s s5 := fun r hr => by
            rw [hregRC1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs4a, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
              hregT1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hregCS r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hreg02 r (fun hm => hr (reg_mem_of_subset rfl hm))]
          have hmem05 : MemEqOutside [(0x1000, 0x1060), (BO_SP_FRAME.toNat + 136, BO_SP_FRAME.toNat + 144)] s s5 := fun a ha => by
            have h0 := ha (0x1000, 0x1060) (by simp)
            have h1 := ha (BO_SP_FRAME.toNat + 136, BO_SP_FRAME.toNat + 144) (by simp)
            rw [hmemRC1 a (fun rng hrng => by simp [hashBufRange] at hrng; subst hrng; exact h0),
              hs4a, jal_getMem, hmemT1 a (fun rng hrng => by simp at hrng; subst hrng; exact h1), hmemCS a, hmem02 a]
          have hs5_2 : s5.getReg .x2 = BO_SP_FRAME := by rw [hreg05 .x2 (by decide), hsp]
          have hs5_21 : s5.getReg .x21 = BitVec.ofNat 64 (rowDepth ri.val) := by rw [hreg05 .x21 (by decide), h21]
          have hs5_22 : s5.getReg .x22 = BitVec.ofNat 64 (bgsShape ri).val := by rw [hreg05 .x22 (by decide), h22]
          have hs5_27 : s5.getReg .x27 = BitVec.ofNat 64 k := by rw [hreg05 .x27 (by decide), h27]
          have hs5_m112 : s5.getMem (BO_SP_FRAME + 112#64) = BitVec.ofNat 64 (bgsEdgeBase ri) := by
            rw [hmem05 _ (fun rng hrng => by
              simp at hrng
              rcases hrng with rfl | rfl
              · right; decide
              · left; decide)]
            exact hm112
          have hed_lt : bgsEdgeBase ri + dep < 178 := by fin_cases ri <;> simp [bgsEdgeBase] <;> omega
          have heb_dep : BitVec.ofNat 64 (bgsEdgeBase ri) + BitVec.ofNat 64 dep = BitVec.ofNat 64 (bgsEdgeBase ri + dep) :=
            bv_ofNat_add _ _
          -- `[212..226]` store `mid` to `NARR[edgeBase + dep]` and compute cap addr
          have hstSt := symRun_reloc boSymETapSt boIndepETapSt (boSub 212 15 boBlkETapSt rfl (by decide)) s5 hs5_pc'
            (by simp only [Result.obligs, boSymETapSt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                  hs5_2, hs5_21, hs5_27, hdep_bv, hs5_m112, heb_dep, show (5#64 : Word).toNat % 64 = 5 from rfl,
                  bo_narr_addr _ hed_lt, bo_narr_addr8 _ hed_lt, bo_narr_addr16 _ hed_lt,
                  bo_narr_addr_fold8 _ hed_lt, bo_narr_addr_fold16 _ hed_lt, BitVec.add_zero, and_true, true_and]
                refine ⟨?_, ?_, ?_, by decide⟩ <;> (apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
          set s6 := boSymETapSt.res.st.toState s5 (boSymETapSt.res.pc.eval s5 + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 212)) - 0x1000#64)) with hs6
          have hs6_pc : s6.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 227) := by rw [hs6, SymState.toState_pc]; simp only [boSymETapSt.res, E.eval]; decide
          have hregSt : RegsPreserved [.x5, .x6, .x30] s5 s6 := SymState.regsPreserved (by decide) s5 _
          have hmemSt : MemEqOutside [(ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + dep), ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + dep + 1))] s5 s6 := by
            rw [hs6]; apply SymState.memEqOutside s5 _
            intro kv hkv a ha; have h0 := ha (ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + dep), ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + dep + 1)) (by simp)
            simp only [boSymETapSt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl | rfl | rfl <;>
              (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hs5_2, hs5_21, hs5_27, hdep_bv, hs5_m112, heb_dep,
                 show (5#64 : Word).toNat % 64 = 5 from rfl, bo_narr_addr _ hed_lt, bo_narr_addr8 _ hed_lt,
                 bo_narr_addr16 _ hed_lt, bo_narr_addr_fold8 _ hed_lt, bo_narr_addr_fold16 _ hed_lt, BitVec.add_zero] at heq
               have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega)
          have hne0_8 : ADDR_NARR + BitVec.ofNat 64 (32 * (bgsEdgeBase ri + dep)) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (bgsEdgeBase ri + dep) + 8) := by
            intro h; have := congrArg BitVec.toNat h; simp [ADDR_NARR, BitVec.toNat_add] at this; omega
          have hne0_16 : ADDR_NARR + BitVec.ofNat 64 (32 * (bgsEdgeBase ri + dep)) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (bgsEdgeBase ri + dep) + 16) := by
            intro h; have := congrArg BitVec.toNat h; simp [ADDR_NARR, BitVec.toNat_add] at this; omega
          have hne8_16 : ADDR_NARR + BitVec.ofNat 64 (32 * (bgsEdgeBase ri + dep) + 8) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (bgsEdgeBase ri + dep) + 16) := by
            intro h; have := congrArg BitVec.toNat h; simp [ADDR_NARR, BitVec.toNat_add] at this; omega
          have hs6_narr : NarrNodeC s6 (bgsEdgeBase ri + dep) mid := by
            refine ⟨?_, ?_, ?_⟩
            · rw [hs6, SymState.toState_getMem]; simp only [boSymETapSt.res, memEval, Addr.eval, E.eval, BinOp.eval,
                hs5_2, hs5_21, hs5_27, hdep_bv, hs5_m112, heb_dep, show (5#64 : Word).toNat % 64 = 5 from rfl,
                bo_narr_addr _ hed_lt, bo_narr_addr8 _ hed_lt, bo_narr_addr16 _ hed_lt,
                bo_narr_addr_fold8 _ hed_lt, bo_narr_addr_fold16 _ hed_lt, BitVec.add_zero,
                if_neg hne0_16, if_neg hne0_8, ↓reduceIte, hs5_10]
            · rw [hs6, SymState.toState_getMem]; simp only [boSymETapSt.res, memEval, Addr.eval, E.eval, BinOp.eval,
                hs5_2, hs5_21, hs5_27, hdep_bv, hs5_m112, heb_dep, show (5#64 : Word).toNat % 64 = 5 from rfl,
                bo_narr_addr _ hed_lt, bo_narr_addr8 _ hed_lt, bo_narr_addr16 _ hed_lt,
                bo_narr_addr_fold8 _ hed_lt, bo_narr_addr_fold16 _ hed_lt, BitVec.add_zero,
                if_neg hne8_16, ↓reduceIte, hs5_11]
            · rw [hs6, SymState.toState_getMem]; simp only [boSymETapSt.res, memEval, Addr.eval, E.eval, BinOp.eval,
                hs5_2, hs5_21, hs5_27, hdep_bv, hs5_m112, heb_dep, show (5#64 : Word).toNat % 64 = 5 from rfl,
                bo_narr_addr _ hed_lt, bo_narr_addr8 _ hed_lt, bo_narr_addr16 _ hed_lt,
                bo_narr_addr_fold8 _ hed_lt, bo_narr_addr_fold16 _ hed_lt, BitVec.add_zero, ↓reduceIte, hs5_12]
          have hs6_30 : s6.getReg .x30 = BitVec.ofNat 64 dep := by
            rw [hs6, SymState.toState_getReg]; simp only [boSymETapSt.res, RegFile.get, E.eval, BinOp.eval, hs5_21, hs5_27, hdep_bv]
          have hs6_5 : s6.getReg .x5 = DATA_BASE + BitVec.ofNat 64 (544 + 8 * (bgsShape ri).val + dep) := by
            rw [hs6, SymState.toState_getReg]
            simp only [boSymETapSt.res, RegFile.get, E.eval, BinOp.eval, hs5_21, hs5_22, hs5_27, hdep_bv,
              show (3#64 : Word).toNat % 64 = 3 from rfl]
            exact bo_ecap_addr ri ⟨dep, hdep_lt4⟩
          -- `[227]` LBU edge cap
          have hfLbu2 : fetch signImage s6 = some (.base (.LBU .x7 .x5 0#12)) := by
            rw [CodeAt.fetch_at codeAt_SG_bgs_build_owner 227 0x0002c383#32 rfl s6 hs6_pc]; rfl
          have hstLbu2 := Steps.of_lbu hfLbu2 (by
            rw [hs6_5]
            rcases (by omega : dep = 0 ∨ dep = 1 ∨ dep = 2 ∨ dep = 3) with hdep | hdep | hdep | hdep <;>
              rw [hdep] <;> fin_cases ri <;> decide)
          set s6a := (s6.setReg .x7 ((s6.getByte (s6.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s6.pc + 4#64) with hs6a
          have hs6a_pc : s6a.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 228) := by change s6.pc + 4#64 = _; rw [hs6_pc]; decide
          have hs6a_7 : s6a.getReg .x7 = BitVec.ofNat 64 (rowCap ri.val dep) := by
            have hro6 : RodataAt s6 := (hro.of_memEqOutside hmem05 (fun rng hrng => by
              simp at hrng; rcases hrng with rfl | rfl <;> decide)).of_memEqOutside hmemSt
              (fun rng hrng => by simp at hrng; subst hrng; simp [ADDR_NARR, RODATA_LO]; omega)
            rw [hs6a, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs6_5]
            change (s6.getByte (DATA_BASE + BitVec.ofNat 64 (544 + 8 * (bgsShape ri).val + dep) + 0#64)).zeroExtend 64 = _
            rw [BitVec.add_zero, hro6.shapeCap (bgsShape ri) ⟨dep, hdep_lt5⟩, hcap_byte]
            exact bv_ofNat_zext8 _ (by omega)
          -- `[228..238]` prepare second `run_chain_c(cap - eDig, eDig)`
          have hs6a_2 : s6a.getReg .x2 = BO_SP_FRAME := by
            rw [hs6a, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregSt .x2 (by decide), hs5_2]
          have hs6a_8 : s6a.getReg .x8 = BitVec.ofNat 64 ri.val := by
            rw [hs6a, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregSt .x8 (by decide), hreg05 .x8 (by decide), h8]
          have hs6a_30 : s6a.getReg .x30 = BitVec.ofNat 64 dep := by
            rw [hs6a, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs6_30]
          have hstT2 := symRun_reloc boSymETap2 boIndepETap2 (boSub 228 11 boBlkETap2 rfl (by decide)) s6a hs6a_pc
            (by simp only [Result.obligs, boSymETap2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                  hs6a_8, hs6a_30, hs6a_2, show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
                  bo_dig_addr ri ⟨dep, hdep_lt5⟩, and_true, true_and]
                constructor
                · decide
                · apply accessValid_of_nat <;> (simp only [ADDR_DIGS, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; have := ri.isLt; omega))
          set s7 := boSymETap2.res.st.toState s6a (boSymETap2.res.pc.eval s6a + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 228)) - 0x1000#64)) with hs7
          have hs7_pc : s7.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 239) := by rw [hs7, SymState.toState_pc]; simp only [boSymETap2.res, E.eval]; decide
          have hregT2 : RegsPreserved [.x5, .x6, .x13, .x14, .x15, .x16, .x17] s6a s7 := SymState.regsPreserved (by decide) s6a _
          have hmemT2 : ∀ a, s7.getMem a = s6a.getMem a := SymState.memEq_of_nil boMemNilETap2 s6a _
          have hs6a_dig : s6a.getMem (ADDR_DIGS + BitVec.ofNat 64 (64 * ri.val + 8 * dep)) = BitVec.ofNat 64 eDig := by
            rw [hs6a, MachineState.getMem_setPC, MachineState.getMem_setReg,
              hmemSt _ (fun rng hrng => by simp at hrng; subst hrng; left; simp [ADDR_DIGS, ADDR_NARR, BitVec.toNat_add]; have := ri.isLt; omega),
              hmem05 _ (fun rng hrng => by
                simp at hrng
                rcases hrng with rfl | rfl
                · right; simp [ADDR_DIGS, BitVec.toNat_add]; have := ri.isLt; omega
                · left; simp [ADDR_DIGS, BO_SP_FRAME, BitVec.toNat_add]; have := ri.isLt; omega)]
            exact decodedInMem_dig s d hdec ri dep (by dsimp only [dep]; split <;> omega)
          have hs6a_sp136 : s6a.getMem (BO_SP_FRAME + 136#64) = w0BgsEdge ri.val ow dep idx 0 := by
            rw [hs6a, MachineState.getMem_setPC, MachineState.getMem_setReg,
              hmemSt _ (fun rng hrng => by simp at hrng; subst hrng; right; simp [ADDR_NARR, BO_SP_FRAME]; omega),
              hmemRC1 _ (fun rng hrng => by simp [hashBufRange] at hrng; subst hrng; right; decide),
              hs4a, jal_getMem, hs4_sp136]
          -- `[239]` JAL `run_chain_c(cap - eDig, eDig)`
          have hfjR2 : fetch signImage s7 = some (.base (.JAL .x1 (-3164#21))) := by
            rw [CodeAt.fetch_at codeAt_SG_bgs_build_owner 239 0xba4ff0ef#32 rfl s7 hs7_pc]; rfl
          have hstJR2 := Steps.of_jal_ra hfjR2
          set s7a := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 (-3164#21)) with hs7a
          have hrc2 := runChainC_spec codeAt_SG_run_chain_c s7a (by change s7.pc + _ = _; rw [hs7_pc]; decide)
            (w0BgsEdge ri.val ow dep idx 0) (BitVec.ofNat 64 d.pos.val) 28 (rowCap ri.val dep - eDig) eDig
            (by decide) (by omega) mid
            (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hregT2 .x10 (by decide), hs6a, MachineState.getReg_setPC,
                  MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregSt .x10 (by decide), hs5_10])
            (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hregT2 .x11 (by decide), hs6a, MachineState.getReg_setPC,
                  MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregSt .x11 (by decide), hs5_11])
            (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hregT2 .x12 (by decide), hs6a, MachineState.getReg_setPC,
                  MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregSt .x12 (by decide), hs5_12])
            (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
                simp only [boSymETap2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs6a_2, hs6a_sp136])
            (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
                simp only [boSymETap2.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, hs6a, MachineState.getReg_setPC,
                  MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ Reg.x20), hregSt .x20 (by decide), hreg05 .x20 (by decide), h20])
            (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]; simp [boSymETap2.res, RegFile.get, E.eval])
            (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
                simp only [boSymETap2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs6a_8, hs6a_30, hs6a_7,
                  show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
                  bo_dig_addr ri ⟨dep, hdep_lt5⟩, hs6a_dig]
                exact bv_ofNat_sub hdig_le (by omega))
            (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
                simp only [boSymETap2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs6a_8, hs6a_30,
                  show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
                  bo_dig_addr ri ⟨dep, hdep_lt5⟩, hs6a_dig])
          have hpre2 := SimRun.steps_then (((hstSt.trans hstLbu2).trans hstT2).trans hstJR2) hrc2
          refine (SimRun.bind_flat hpre2 (m₂ := 7) (fun s8 top c2 hP2 _ => by
            obtain ⟨c2', ⟨hs8_pc, hs8_10, hs8_11, hs8_12, hregRC2, hmemRC2, hc2_st, hc2_cyc, hc2_blk, _⟩, _, hc2_eq⟩ := hP2
            have hs8_pc' : s8.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 240) := by rw [hs8_pc, hs7a, jal_getReg_x1, hs7_pc]; decide
            have hstJ := symRun_reloc boSymETapJmp boIndepETapJmp (boSub 240 1 boBlkETapJmp rfl (by decide)) s8 hs8_pc'
              (by simp [Result.obligs, boSymETapJmp.res, Oblig.all])
            set s9 := boSymETapJmp.res.st.toState s8 (boSymETapJmp.res.pc.eval s8 + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 240)) - 0x1000#64)) with hs9
            have hs9_pc : s9.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 243) := by rw [hs9, SymState.toState_pc]; simp only [boSymETapJmp.res, E.eval]; decide
            have hregJ : ∀ r, s9.getReg r = s8.getReg r := fun r => by rw [hs9, SymState.toState_getReg]; cases r <;> rfl
            have hmemJ : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil boMemNilETapJmp s8 _
            have hreg09 : RegsPreserved boEdgeClob s s9 := fun r hr => by
              rw [hregJ r, hregRC2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs7a, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
                hregT2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs6a, MachineState.getReg_setPC,
                MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by subst h; decide)),
                hregSt r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg05 r hr]
            have hs9_27 : s9.getReg .x27 = BitVec.ofNat 64 k := (hreg09 .x27 (by decide)).trans h27
            obtain ⟨t, hstP, htpc, ht24, ht25, ht26, ht31, hregP, hmemP⟩ :=
              hPost s9 top hs9_pc ((hregJ .x10).trans hs8_10) ((hregJ .x11).trans hs8_11) ((hregJ .x12).trans hs8_12)
                ((hreg09 .x23 (by decide)).trans h23) hs9_27
            have hmem6t : MemEqOutside hashBufRange s6 t := fun a ha => by
              rw [hmemP a, hmemJ a, hmemRC2 a ha, hs7a, jal_getMem, hmemT2 a, hs6a, MachineState.getMem_setPC, MachineState.getMem_setReg]
            refine (SimRun.of_steps_val (top, mid) (hstJ.trans hstP)).conseq (by simp [boSymETapJmp.res]) ?_
            rintro t' eP c0 ⟨rfl, rfl, rfl⟩ _
            refine ⟨htpc, (hregP .x23 (by decide)).trans ((hreg09 .x23 (by decide)).trans h23), ht24, ht25, ht26,
              (hregP .x27 (by decide)).trans hs9_27, ht31,
              fun _ => by
                have hebD49 : bgsEdgeBase ri + rowDepth ri.val ≤ 49 := by fin_cases ri <;> decide
                exact ⟨by rw [hmem6t _ (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; right; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]; exact hs6_narr.1,
                  by rw [hmem6t _ (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; right; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]; exact hs6_narr.2.1,
                  by rw [hmem6t _ (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; right; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]; exact hs6_narr.2.2⟩,
              fun r hr => (hregP r (fun hm => hr (reg_mem_of_subset rfl hm))).trans (hreg09 r hr),
              fun a ha => by
                have hN := ha (ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + dep), ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + dep + 1)) (by simp)
                have hH := ha (0x1000, 0x1060) (by simp)
                have hS := ha (BO_SP_FRAME.toNat + 136, BO_SP_FRAME.toNat + 144) (by simp)
                rw [hmem6t a (fun rng hrng => by simp [hashBufRange] at hrng; subst hrng; exact hH),
                  hmemSt a (fun rng hrng => by simp at hrng; subst hrng; exact hN),
                  hmem05 a (fun rng hrng => by simp at hrng; rcases hrng with rfl | rfl <;> [exact hH; exact hS])],
              by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, boSymECapAddr.res, boSymEPrep.res, boSymEChkSib.res,
                boSymETap1.res, boSymETapSt.res, boSymETap2.res, boSymETapJmp.res] at hc1_st hc2_st ⊢; omega,
              by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, boSymECapAddr.res, boSymEPrep.res, boSymEChkSib.res,
                boSymETap1.res, boSymETapSt.res, boSymETap2.res, boSymETapJmp.res, ORACLE_QUERY_RISCV_CYCLES] at hc1_cyc hc2_cyc ⊢; omega,
              by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, hc1_blk, hc2_blk]; omega⟩)).conseq
            (by simp only [boSymETapSt.res, boSymETap2.res]; omega) (fun _ _ _ h _ => h))).conseq
        (by simp only [boSymECapAddr.res, boSymEPrep.res, boSymEChkSib.res, boSymETap1.res]; omega) (fun _ _ _ h _ => by simpa [hdt] using h)
    · -- `tap = true`, `idx ≠ sib`: jump to `[241]` full chain
      have hdt : doTap = false := by simp [doTap, htap, hsibEq]
      have hne_bv : (BitVec.ofNat 64 idx != BitVec.ofNat 64 ((bgsRoundLf d ri / 2 ^ k) ^^^ 1)) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h; have := congrArg BitVec.toNat h
        have htl := bgsRoundLf_lt_pow d ri
        have htl16 : bgsRoundLf d ri < 16 := lt_of_lt_of_le htl (by unfold rowDepth; split <;> decide)
        have hdiv16 : bgsRoundLf d ri / 2 ^ k < 16 := lt_of_le_of_lt (Nat.div_le_self _ _) htl16
        have hxor_lt : (bgsRoundLf d ri / 2 ^ k) ^^^ 1 < 16 := Nat.xor_lt_two_pow (n := 4) hdiv16 (by decide)
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact hsibEq this
      have hs3_pc : s3.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 241) := by
        rw [hs3, SymState.toState_pc]
        simp only [boSymEChkSib.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
          hs2_sp, hmem02, hm120, hreg02 .x27 (by decide), h27, hshk, hsib_bv, hs2_31, hne_bv, ↓reduceIte]; decide
      exact hFullFrom s3 _ (by simp [boSymECapAddr.res, boSymEPrep.res, boSymEChkSib.res]) (hstTo2.trans hstCS) hs3_pc
        (by rw [hregCS .x7 (by decide), hs2_7]) (by rw [hregCS .x10 (by decide), hs2_10])
        (by rw [hregCS .x11 (by decide), hs2_11]) (by rw [hregCS .x12 (by decide), hs2_12])
        (by rw [hregCS .x13 (by decide), hs2_13]) (by rw [hregCS .x14 (by decide), hs2_14])
        (by rw [hregCS .x15 (by decide), hs2_15]) (by rw [hregCS .x16 (by decide), hs2_16])
        (fun r hr => by rw [hregCS r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg02 r (fun hm => hr (reg_mem_of_subset rfl hm))])
        (fun a => (hmemCS a).trans (hmem02 a)) hdt

/-! ### Section 5: Stack-Tree Induction (`bo_subtree_spec`) & Full `bgsBuildOwner_spec` -/

private def boSubSteps : Nat → Nat
  | 0 => 635
  | k + 1 => 2 * boSubSteps k + 930

private def boSubCycles : Nat → Nat
  | 0 => 2950
  | k + 1 => 2 * boSubCycles k + 4500

private theorem xor1_ne_2p_of_out {x k p : Nat}
    (hout : ¬ (p * 2 ^ (k + 1) ≤ x ∧ x < (p + 1) * 2 ^ (k + 1))) :
    (x / 2 ^ k) ^^^ 1 ≠ 2 * p ∧ (x / 2 ^ k) ^^^ 1 ≠ 2 * p + 1 := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hne_div : x / 2 ^ (k + 1) ≠ p := by
    intro h
    have h1 : p * 2 ^ (k + 1) ≤ x := by rw [← h]; exact Nat.div_mul_le_self x _
    have h2 : x < (p + 1) * 2 ^ (k + 1) := by
      have := Nat.lt_div_mul_add (a := x) (Nat.pow_pos (by decide : 0 < 2) (n := k + 1))
      rw [h] at this; linarith
    exact hout ⟨h1, h2⟩
  have hq : (x / 2 ^ k) / 2 ≠ p := by
    rwa [Nat.div_div_eq_div_mul, show 2 ^ k * 2 = 2 ^ (k + 1) by rw [hpow]; ring]
  have hxor_div : ((x / 2 ^ k) ^^^ 1) / 2 = (x / 2 ^ k) / 2 := by
    set q := x / 2 ^ k
    have hq2 : q = 2 * (q / 2) + q % 2 := (Nat.div_add_mod q 2).symm
    rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
    · have hx : q ^^^ 1 = 2 * (q / 2) + 1 := by
        conv_lhs => rw [hq2, h0, Nat.add_zero]
        exact nat_two_mul_xor_one (q / 2)
      rw [hx]; omega
    · have hx : q ^^^ 1 = 2 * (q / 2) := by
        conv_lhs => rw [show q = 2 * (q / 2) + 1 by omega, ← nat_two_mul_xor_one (q / 2),
          Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      rw [hx]; omega
  constructor <;> (intro heq; have := congrArg (· / 2) heq; rw [hxor_div] at this; omega)

private theorem narrNodeC_of_memEqOutside {u1 u2 : MachineState} {ranges : List (Nat × Nat)}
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

private theorem bo_subtree_spec (skSeed : Node) (d : HMsgDecoded) (ri : Fin 12) (ow : Nat)
    (how : ow < 256) (nextBuf : Word) (hbuf : nextBuf = ADDR_ROW_A ∨ nextBuf = ADDR_ROW_B)
    (nextRow : Nat → NodeC) (tap : Bool) :
    ∀ (k p : Nat), k ≤ rowDepth ri.val → (p + 1) * 2 ^ k ≤ 2 ^ rowDepth ri.val →
      ∀ (s : MachineState),
        s.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 57) →
        s.getReg .x23 = BitVec.ofNat 64 (p * 2 ^ k) →
        BoLoopInv s skSeed d ri ow nextBuf nextRow tap →
        let active := tap && decide (p * 2 ^ k ≤ bgsRoundLf d ri ∧ bgsRoundLf d ri < (p + 1) * 2 ^ k)
        SimRun signImage s
          (bgsOwnerSubtreeIdeal skSeed (BitVec.ofNat 64 d.pos.val) ri ow
            (boLeafNext ri ow nextRow) tap (bgsRoundLf d ri) (bgsRoundDig d ri) k p)
          (boSubSteps k)
          (fun t res c =>
            t.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * (if k < rowDepth ri.val then 174 else 286)) ∧
            t.getReg .x23 = BitVec.ofNat 64 ((p + 1) * 2 ^ k - 1) ∧
            t.getReg .x24 = res.root.1 ∧
            t.getReg .x25 = res.root.2.1.zeroExtend 64 ∧
            t.getReg .x26 = quint64 res.root.2.2 ∧
            t.getReg .x27 = BitVec.ofNat 64 k ∧
            (tap = true → rowHasGuard ri.val = true → p * 2 ^ k ≤ bgsRoundLf d ri → bgsRoundLf d ri < (p + 1) * 2 ^ k →
              NarrNodeC t (bgsEdgeBase ri - 1) res.guard) ∧
            (tap = true → p * 2 ^ k ≤ bgsRoundLf d ri → bgsRoundLf d ri < (p + 1) * 2 ^ k →
              ∀ j : Fin 4, rowDepth ri.val - k ≤ j.val → j.val < rowDepth ri.val →
                NarrNodeC t (bgsEdgeBase ri + j.val) (res.edges j)) ∧
            RegsPreserved boSubClob s t ∧
            MemEqOutside (boSubWorkRanges ri active k) s t ∧
            c.steps ≤ boSubSteps k ∧
            c.cycles ≤ boSubCycles k ∧
            c.blocks = bgsSubBlocks ri k) := by
  intro k
  induction k with
  | zero =>
    intro p _ hp s hpc h23 hinv
    dsimp only
    have hplt : p < 2 ^ rowDepth ri.val := by simpa using hp
    have hDpos : 0 < rowDepth ri.val := by unfold rowDepth; split <;> decide
    have hact_eq : (tap && decide (p = bgsRoundLf d ri)) = (tap && decide (p * 2 ^ 0 ≤ bgsRoundLf d ri ∧ bgsRoundLf d ri < (p + 1) * 2 ^ 0)) := by
      congr 1; apply decide_eq_decide.mpr; simp; omega
    have hleaf := bo_leaf_spec skSeed d ri ow p how hplt nextBuf hbuf nextRow tap s hpc (by simpa using h23) hinv
    refine hleaf.conseq (by simp [boSubSteps]) ?_
    rintro t res c ⟨htpc, ht23, ht24, ht25, ht26, ht27, hgn, hreg, hmem, hst, hcyc, hblk⟩ _
    refine ⟨by simpa [hDpos] using htpc, by simpa using ht23, ht24, ht25, ht26, ht27,
      fun ht hrg hlo hhi => hgn ht hrg (by simp at hlo hhi; omega),
      fun _ _ _ j hj1 hj2 => by omega,
      hreg.mono (fun _ h => reg_mem_of_subset rfl h), by rwa [← hact_eq],
      by simp [boSubSteps]; omega, by simp [boSubCycles]; omega, hblk⟩
  | succ k ih =>
    intro p hk hp s hpc h23 hinv
    dsimp only
    set active := tap && decide (p * 2 ^ (k + 1) ≤ bgsRoundLf d ri ∧ bgsRoundLf d ri < (p + 1) * 2 ^ (k + 1)) with hact_def
    set actL := tap && decide ((2 * p) * 2 ^ k ≤ bgsRoundLf d ri ∧ bgsRoundLf d ri < (2 * p + 1) * 2 ^ k) with hactL_def
    set actR := tap && decide ((2 * p + 1) * 2 ^ k ≤ bgsRoundLf d ri ∧ bgsRoundLf d ri < (2 * p + 2) * 2 ^ k) with hactR_def
    have hactL_imp : actL = true → active = true := fun h => by
      simp only [hactL_def, hact_def, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      exact ⟨h.1, by rw [hpow]; nlinarith, by rw [hpow]; nlinarith⟩
    have hactR_imp : actR = true → active = true := fun h => by
      simp only [hactR_def, hact_def, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      exact ⟨h.1, by rw [hpow]; nlinarith, by rw [hpow]; nlinarith⟩
    have hdoTapL_imp : (tap && decide (2 * p = (bgsRoundLf d ri / 2 ^ k) ^^^ 1)) = true → active = true := fun h => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [hact_def, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨h.1, ?_⟩
      by_contra hout
      exact (xor1_ne_2p_of_out hout).1 h.2.symm
    have hdoTapR_imp : (tap && decide (2 * p + 1 = (bgsRoundLf d ri / 2 ^ k) ^^^ 1)) = true → active = true := fun h => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [hact_def, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨h.1, ?_⟩
      by_contra hout
      exact (xor1_ne_2p_of_out hout).2 h.2.symm
    have hklt : k < rowDepth ri.val := by omega
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hDle4 : rowDepth ri.val ≤ 4 := by unfold rowDepth; split <;> decide
    have h2p_lt : (2 * p + 1) * 2 ^ k ≤ 2 ^ rowDepth ri.val := by rw [hpow2] at hp; nlinarith
    have h2p1_lt : (2 * p + 2) * 2 ^ k ≤ 2 ^ rowDepth ri.val := by rw [hpow2] at hp; nlinarith
    have hLstart : p * 2 ^ (k + 1) = (2 * p) * 2 ^ k := by ring
    have hposL : 1 ≤ (2 * p + 1) * 2 ^ k := by nlinarith
    have hposR : 1 ≤ (2 * p + 2) * 2 ^ k := by nlinarith
    have hloL : (2 * p) * 2 ^ k + 2 ^ k = (2 * p + 1) * 2 ^ k := by ring
    have hloR : (2 * p + 1) * 2 ^ k + 2 ^ k = (2 * p + 2) * 2 ^ k := by ring
    have hloR2 : (2 * p + 1 + 1) * 2 ^ k = (2 * p + 2) * 2 ^ k := by ring
    have hp2_lt16 : 2 * p + 1 < 16 := by
      have h16 : 2 ^ rowDepth ri.val ≤ 16 := by unfold rowDepth; split <;> decide
      nlinarith
    have hLend : (2 * p + 1) * 2 ^ k - 1 < 2 ^ rowDepth ri.val := by omega
    have hRend : (2 * p + 2) * 2 ^ k - 1 < 2 ^ rowDepth ri.val := by omega
    have hdivL : ((2 * p + 1) * 2 ^ k - 1) / 2 ^ k = 2 * p :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have hdivR : ((2 * p + 2) * 2 ^ k - 1) / 2 ^ k = 2 * p + 1 :=
      Nat.div_eq_of_lt_le (by omega) (by rw [hloR2]; omega)
    set dep := rowDepth ri.val - 1 - k
    have hdep_lt4 : dep < 4 := by omega
    have hebD49 : bgsEdgeBase ri + rowDepth ri.val ≤ 49 := by fin_cases ri <;> decide
    -- 1. Left subtree `(k, 2 * p)`
    have hLeft := ih (2 * p) (by omega) h2p_lt s hpc (by rw [← hLstart]; exact h23) hinv
    unfold bgsOwnerSubtreeIdeal; dsimp only
    refine (SimRun.bind_flat hLeft (m₂ := boSubSteps k + 930)
      (Q := fun t (res : BgsOwnerRes) c =>
        t.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * (if k + 1 < rowDepth ri.val then 174 else 286)) ∧
        t.getReg .x23 = BitVec.ofNat 64 ((p + 1) * 2 ^ (k + 1) - 1) ∧
        t.getReg .x24 = res.root.1 ∧ t.getReg .x25 = res.root.2.1.zeroExtend 64 ∧
        t.getReg .x26 = quint64 res.root.2.2 ∧ t.getReg .x27 = BitVec.ofNat 64 (k + 1) ∧
        (tap = true → rowHasGuard ri.val = true → p * 2 ^ (k + 1) ≤ bgsRoundLf d ri → bgsRoundLf d ri < (p + 1) * 2 ^ (k + 1) →
          NarrNodeC t (bgsEdgeBase ri - 1) res.guard) ∧
        (tap = true → p * 2 ^ (k + 1) ≤ bgsRoundLf d ri → bgsRoundLf d ri < (p + 1) * 2 ^ (k + 1) →
          ∀ j : Fin 4, rowDepth ri.val - (k + 1) ≤ j.val → j.val < rowDepth ri.val →
            NarrNodeC t (bgsEdgeBase ri + j.val) (res.edges j)) ∧
        RegsPreserved boSubClob s t ∧
        MemEqOutside (boSubWorkRanges ri active (k + 1)) s t ∧
        c.steps ≤ boSubSteps (k + 1) ∧ c.cycles ≤ boSubCycles (k + 1) ∧ c.blocks = bgsSubBlocks ri (k + 1))
      (fun s1 resL c1 hP1 _ => by
        obtain ⟨hs1_pc, hs1_23, hs1_24, hs1_25, hs1_26, hs1_27, hgn1, hed1, hreg1, hmem1, hc1_st, hc1_cyc, hc1_blk⟩ := hP1
        change MemEqOutside (boSubWorkRanges ri actL k) s s1 at hmem1
        rw [if_pos hklt] at hs1_pc
        have hinv1 : BoLoopInv s1 skSeed d ri ow nextBuf nextRow tap :=
          hinv.of_memEqOutside (fun r hr => hreg1 r (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
            hmem1 hbuf (boSubWorkRanges_disj_inv ri actL k (by omega) nextBuf hbuf)
        -- 2. Left edge chain `(dep, 2 * p)`
        have hEdgeL := bo_edge_spec skSeed d ri ow ((2 * p + 1) * 2 ^ k - 1) k (2 * p) how hLend hklt hdivL.symm
          nextBuf hbuf nextRow tap resL.root s1 hs1_pc hs1_23 hs1_24 hs1_25 hs1_26 hs1_27 hinv1
        refine (SimRun.bind_flat hEdgeL (m₂ := boSubSteps k + 505) (fun s2 eL c2 hP2 _ => by
          obtain ⟨hs2_pc, hs2_23, hs2_24, hs2_25, hs2_26, hs2_27, _, hen2, hreg2, hmem2, hc2_st, hc2_cyc, hc2_blk⟩ := hP2
          have heven : (2 * p) % 2 = 0 := by omega
          rw [if_pos heven] at hs2_pc
          -- 3. Push `eL.1` to `ADDR_OSTACK[k]`, advance `s7` to `(2*p+1)*2^k < 2^depth`, jump to `[57]`
          have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
          have hstPush := symRun_reloc boSymPush boIndepPush (boSub 249 8 boBlkPush rfl (by decide)) s2 hs2_pc
            (by simp only [Result.obligs, boSymPush.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                  hs2_27, hsh5, bo_ostack_addr_fold0 k (by omega), bo_ostack_addr_fold8 k (by omega),
                  bo_ostack_addr_fold16 k (by omega), BitVec.add_zero, and_true, true_and]
                refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;> (simp only [ADDR_OSTACK, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
          set s2a := boSymPush.res.st.toState s2 (boSymPush.res.pc.eval s2 + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 249)) - 0x1000#64)) with hs2a
          have hs2a_pc : s2a.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 286) := by rw [hs2a, SymState.toState_pc]; simp only [boSymPush.res, E.eval]; decide
          have hregPush : RegsPreserved [.x5, .x6] s2 s2a := SymState.regsPreserved (by decide) s2 _
          have hmemPush : MemEqOutside [(ADDR_OSTACK.toNat + 32 * k, ADDR_OSTACK.toNat + 32 * (k + 1))] s2 s2a := by
            rw [hs2a]; apply SymState.memEqOutside s2 _
            intro kv hkv a ha; have h0 := ha (ADDR_OSTACK.toNat + 32 * k, ADDR_OSTACK.toNat + 32 * (k + 1)) (by simp)
            simp only [boSymPush.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl | rfl | rfl <;>
              (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hs2_27, hsh5, bo_ostack_addr_fold0 k (by omega),
                 bo_ostack_addr_fold8 k (by omega), bo_ostack_addr_fold16 k (by omega), BitVec.add_zero] at heq
               have := congrArg BitVec.toNat heq; simp only [ADDR_OSTACK, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega)
          have hneO08 : ADDR_OSTACK + BitVec.ofNat 64 (32 * k) ≠ ADDR_OSTACK + BitVec.ofNat 64 (32 * k + 8) := by
            intro h; have := congrArg BitVec.toNat h; simp [ADDR_OSTACK, BitVec.toNat_add] at this; omega
          have hneO016 : ADDR_OSTACK + BitVec.ofNat 64 (32 * k) ≠ ADDR_OSTACK + BitVec.ofNat 64 (32 * k + 16) := by
            intro h; have := congrArg BitVec.toNat h; simp [ADDR_OSTACK, BitVec.toNat_add] at this; omega
          have hneO816 : ADDR_OSTACK + BitVec.ofNat 64 (32 * k + 8) ≠ ADDR_OSTACK + BitVec.ofNat 64 (32 * k + 16) := by
            intro h; have := congrArg BitVec.toNat h; simp [ADDR_OSTACK, BitVec.toNat_add] at this; omega
          have hslot2a : OStackSlot s2a k eL.1 := by
            refine ⟨?_, ?_, ?_⟩
            · rw [hs2a, SymState.toState_getMem]; simp only [boSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval,
                hs2_27, hsh5, bo_ostack_addr_fold0 k (by omega), bo_ostack_addr_fold8 k (by omega),
                bo_ostack_addr_fold16 k (by omega), BitVec.add_zero, if_neg hneO016, if_neg hneO08, ↓reduceIte, hs2_24]
            · rw [hs2a, SymState.toState_getMem]; simp only [boSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval,
                hs2_27, hsh5, bo_ostack_addr_fold0 k (by omega), bo_ostack_addr_fold8 k (by omega),
                bo_ostack_addr_fold16 k (by omega), BitVec.add_zero, if_neg hneO816, ↓reduceIte, hs2_25]
            · rw [hs2a, SymState.toState_getMem]; simp only [boSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval,
                hs2_27, hsh5, bo_ostack_addr_fold0 k (by omega), bo_ostack_addr_fold8 k (by omega),
                bo_ostack_addr_fold16 k (by omega), BitVec.add_zero, ↓reduceIte, hs2_26]
          have hs2a_sp : s2a.getReg .x2 = BO_SP_FRAME := by rw [hregPush .x2 (by decide), hreg2 .x2 (by decide), hinv1.1]
          have hstLN := symRun_reloc boSymLfNext boIndepLfNext (boSub 286 3 boBlkLfNext rfl (by decide)) s2a hs2a_pc
            (by simp only [Result.obligs, boSymLfNext.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2a_sp]; decide)
          set s3 := boSymLfNext.res.st.toState s2a (boSymLfNext.res.pc.eval s2a + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 286)) - 0x1000#64)) with hs3
          have hregLN : RegsPreserved [.x5, .x23] s2a s3 := SymState.regsPreserved (by decide) s2a _
          have hmemLN : ∀ a, s3.getMem a = s2a.getMem a := SymState.memEq_of_nil boMemNilLfNext s2a _
          have hadd1 : BitVec.ofNat 64 ((2 * p + 1) * 2 ^ k - 1) + 1#64 = BitVec.ofNat 64 ((2 * p + 1) * 2 ^ k) := by
            rw [bv_ofNat_add]; congr 1; omega
          have hs2a_m128 : s2a.getMem (BO_SP_FRAME + 128#64) = BitVec.ofNat 64 (2 ^ rowDepth ri.val) := by
            have h128to : (BO_SP_FRAME + 128#64).toNat = BO_SP_FRAME.toNat + 128 := by decide
            have hdisjE : ∀ rng ∈ (if (tap && decide (2 * p = (bgsRoundLf d ri / 2 ^ k) ^^^ 1)) = true then
                [(ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + dep), ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + dep + 1)),
                 (0x1000, 0x1060), (BO_SP_FRAME.toNat + 136, BO_SP_FRAME.toNat + 144)]
              else [(0x1000, 0x1060)]), (BO_SP_FRAME + 128#64).toNat < rng.1 ∨ rng.2 ≤ (BO_SP_FRAME + 128#64).toNat := by
              intro rng hrng; rw [h128to]; split at hrng
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                rcases hrng with rfl | rfl | rfl
                · right
                  have heb49 : bgsEdgeBase ri + dep + 1 ≤ 49 := by omega
                  simp only [ADDR_NARR, BO_SP_FRAME, BitVec.toNat_ofNat]; omega
                · right; simp only [BO_SP_FRAME, BitVec.toNat_ofNat]; omega
                · left; omega
              · simp only [List.mem_singleton] at hrng; subst hrng; right; simp only [BO_SP_FRAME, BitVec.toNat_ofNat]; omega
            rw [hmemPush _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; rw [h128to]; right; simp only [ADDR_OSTACK, BO_SP_FRAME, BitVec.toNat_ofNat]; omega),
              hmem2 _ hdisjE]
            exact hinv1.2.2.2.2.2.2.2.2.2.2.2.1
          have hltPow : (BitVec.ofNat 64 ((2 * p + 1) * 2 ^ k)).ult (BitVec.ofNat 64 (2 ^ rowDepth ri.val)) = true := by
            rw [bv_ult_eq]; have h16 : 2 ^ rowDepth ri.val ≤ 16 := by unfold rowDepth; split <;> decide
            rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
            have : (2 * p + 1) * 2 ^ k < 2 ^ rowDepth ri.val := by omega
            simp [this]
          have hs3_pc : s3.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 57) := by
            rw [hs3, SymState.toState_pc]
            simp only [boSymLfNext.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs2a_sp, hs2a_m128,
              hregPush .x23 (by decide), hs2_23, hadd1, hltPow, ↓reduceIte]; decide
          have hs3_23 : s3.getReg .x23 = BitVec.ofNat 64 ((2 * p + 1) * 2 ^ k) := by
            rw [hs3, SymState.toState_getReg]; simp only [boSymLfNext.res, RegFile.get, E.eval, BinOp.eval, hregPush .x23 (by decide), hs2_23, hadd1]
          have hmem13 : MemEqOutside (boSubWorkRanges ri active (k + 1)) s1 s3 := fun a ha => by
            have hH := ha (0x1000, 0x1060) (by unfold boSubWorkRanges; cases active <;> simp)
            have hS := ha (BO_SP_FRAME.toNat + 136, BO_SP_FRAME.toNat + 144) (by unfold boSubWorkRanges; cases active <;> simp)
            have hO := ha (ADDR_OSTACK.toNat, ADDR_OSTACK.toNat + 32 * (k + 1)) (by unfold boSubWorkRanges; cases active <;> simp)
            rw [hmemLN a, hmemPush a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [] at hO ⊢; omega),
              hmem2 a (fun rng hrng => by
                split at hrng
                · rename_i hdt
                  have hactT : active = true := hdoTapL_imp hdt
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl | rfl
                  · have hE := ha (ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + (rowDepth ri.val - (k + 1))),
                        ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + rowDepth ri.val))
                      (by unfold boSubWorkRanges; simp [hactT])
                    have : dep = rowDepth ri.val - (k + 1) := by omega
                    omega
                  · exact hH
                  · exact hS
                · simp only [List.mem_singleton] at hrng; subst hrng; exact hH)]
          have hreg13 : RegsPreserved boSubClob s1 s3 := fun r hr => by
            rw [hregLN r (fun hm => hr (reg_mem_of_subset rfl hm)), hregPush r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm))]
          have hinv3 : BoLoopInv s3 skSeed d ri ow nextBuf nextRow tap :=
            hinv1.of_memEqOutside (fun r hr => hreg13 r (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
              hmem13 hbuf (boSubWorkRanges_disj_inv ri active (k + 1) hk nextBuf hbuf)
          -- 4. Right subtree `(k, 2 * p + 1)`
          have hRight := ih (2 * p + 1) (by omega) h2p1_lt s3 hs3_pc hs3_23 hinv3
          refine (SimRun.bind_flat (SimRun.steps_then (hstPush.trans hstLN) hRight) (m₂ := 490) (fun s4 resR c3 hP3 _ => by
            obtain ⟨c3', ⟨hs4_pc, hs4_23, hs4_24, hs4_25, hs4_26, hs4_27, hgn4, hed4, hreg4, hmem4, hc3_st, hc3_cyc, hc3_blk⟩, _, hc3_eq⟩ := hP3
            change MemEqOutside (boSubWorkRanges ri actR k) s3 s4 at hmem4
            rw [if_pos hklt] at hs4_pc
            have hinv4 : BoLoopInv s4 skSeed d ri ow nextBuf nextRow tap :=
              hinv3.of_memEqOutside (fun r hr => hreg4 r (by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
                hmem4 hbuf (boSubWorkRanges_disj_inv ri actR k (by omega) nextBuf hbuf)
            -- 5. Right edge chain `(dep, 2 * p + 1)`
            have hEdgeR := bo_edge_spec skSeed d ri ow ((2 * p + 2) * 2 ^ k - 1) k (2 * p + 1) how hRend hklt hdivR.symm
              nextBuf hbuf nextRow tap resR.root s4 hs4_pc hs4_23 hs4_24 hs4_25 hs4_26 hs4_27 hinv4
            refine SimRun.bind_flat hEdgeR (m₂ := 70) (fun s5 eR c4 hP4 _ => by
              obtain ⟨hs5_pc, hs5_23, hs5_24, hs5_25, hs5_26, hs5_27, hs5_31, hen5, hreg5, hmem5, hc4_st, hc4_cyc, hc4_blk⟩ := hP4
              have hodd : ¬ (2 * p + 1) % 2 = 0 := by omega
              rw [if_neg hodd] at hs5_pc
              -- 6. Pop `eL.1` from `ADDR_OSTACK[k]`, `hash_merge_c` + `hout_nodec` -> `mAns`
              have hslot5 : OStackSlot s5 k eL.1 := by
                have hdisjO : ∀ off : Nat, off < 24 →
                    s5.getMem (ADDR_OSTACK + BitVec.ofNat 64 (32 * k + off)) =
                      s2a.getMem (ADDR_OSTACK + BitVec.ofNat 64 (32 * k + off)) := fun off hoff => by
                  have hto : (ADDR_OSTACK + BitVec.ofNat 64 (32 * k + off)).toNat = ADDR_OSTACK.toNat + 32 * k + off := by
                    simp only [ADDR_OSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                  have h5 : ∀ rng ∈ (if (tap && decide (2 * p + 1 = (bgsRoundLf d ri / 2 ^ k) ^^^ 1)) = true then
                      [(ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + dep), ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + dep + 1)),
                       (0x1000, 0x1060), (BO_SP_FRAME.toNat + 136, BO_SP_FRAME.toNat + 144)]
                    else [(0x1000, 0x1060)]),
                    (ADDR_OSTACK + BitVec.ofNat 64 (32 * k + off)).toNat < rng.1 ∨ rng.2 ≤ (ADDR_OSTACK + BitVec.ofNat 64 (32 * k + off)).toNat := by
                    intro rng hrng; rw [hto]; split at hrng
                    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with rfl | rfl | rfl
                      · left; simp only [ADDR_OSTACK, ADDR_NARR, BitVec.toNat_ofNat]; omega
                      · right; simp only [ADDR_OSTACK, BitVec.toNat_ofNat]; omega
                      · left; simp only [ADDR_OSTACK, BO_SP_FRAME, BitVec.toNat_ofNat]; omega
                    · simp only [List.mem_singleton] at hrng; subst hrng; right; simp only [ADDR_OSTACK, BitVec.toNat_ofNat]; omega
                  have h4 : ∀ rng ∈ boSubWorkRanges ri actR k,
                      (ADDR_OSTACK + BitVec.ofNat 64 (32 * k + off)).toNat < rng.1 ∨ rng.2 ≤ (ADDR_OSTACK + BitVec.ofNat 64 (32 * k + off)).toNat := by
                    intro rng hrng; rw [hto]; unfold boSubWorkRanges at hrng; cases hR : actR with
                    | false =>
                      simp only [hR, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with rfl | rfl | rfl
                      · right; simp only [ADDR_OSTACK, BitVec.toNat_ofNat]; omega
                      · right; omega
                      · left; simp only [ADDR_OSTACK, BO_SP_FRAME, BitVec.toNat_ofNat]; omega
                    | true =>
                      simp only [hR, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with (hg | he) | (rfl | rfl | rfl)
                      · by_cases hrg : rowHasGuard ri.val = true
                        · simp only [hrg, ↓reduceIte, List.mem_singleton] at hg; subst hg; left; simp only [ADDR_OSTACK, ADDR_NARR, BitVec.toNat_ofNat]; omega
                        · simp only [if_neg hrg, List.not_mem_nil] at hg
                      · by_cases hk0 : 0 < k
                        · simp only [hk0, ↓reduceIte, List.mem_singleton] at he; subst he; left; simp only [ADDR_OSTACK, ADDR_NARR, BitVec.toNat_ofNat]; omega
                        · simp only [if_neg hk0, List.not_mem_nil] at he
                      · right; simp only [ADDR_OSTACK, BitVec.toNat_ofNat]; omega
                      · right; omega
                      · left; simp only [ADDR_OSTACK, BO_SP_FRAME, BitVec.toNat_ofNat]; omega
                  rw [hmem5 _ h5, hmem4 _ h4, hmemLN]
                exact ⟨(hdisjO 0 (by decide)).trans hslot2a.1, (hdisjO 8 (by decide)).trans hslot2a.2.1,
                  (hdisjO 16 (by decide)).trans hslot2a.2.2⟩
              have hstMP := symRun_reloc boSymMergePre boIndepMergePre (boSub 257 22 boBlkMergePre rfl (by decide)) s5 hs5_pc
                (by simp only [Result.obligs, boSymMergePre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                      hs5_27, hsh5, bo_ostack_addr_fold0 k (by omega), bo_ostack_addr_fold8 k (by omega),
                      bo_ostack_addr_fold16 k (by omega), BitVec.add_zero, and_true, true_and]
                    refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;> (simp only [ADDR_OSTACK, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
              set s6 := boSymMergePre.res.st.toState s5 (boSymMergePre.res.pc.eval s5 + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 257)) - 0x1000#64)) with hs6
              have hs6_pc : s6.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 279) := by rw [hs6, SymState.toState_pc]; simp only [boSymMergePre.res, E.eval]; decide
              have hregMP : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x30, .x31] s5 s6 := SymState.regsPreserved (by decide) s5 _
              have hmemMP : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil boMemNilMergePre s5 _
              have hinv5 : BoLoopInv s5 skSeed d ri ow nextBuf nextRow tap :=
                hinv4.of_memEqOutside (fun r hr => hreg5 r (by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
                  hmem5 hbuf (fun rng hrng => by
                    have heb49 : bgsEdgeBase ri + dep + 1 ≤ 49 := by omega
                    split at hrng <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng <;>
                      rcases hrng with rfl | rfl | rfl <;> rcases hbuf with rfl | rfl <;>
                      (simp only [ADDR_NARR, BO_SP_FRAME, RODATA_LO, DATA_BASE, ADDR_ROW_A, ADDR_ROW_B, BitVec.toNat_ofNat]; omega))
              have hshr1 : BitVec.ofNat 64 (2 * p + 1) >>> 1 = BitVec.ofNat 64 p := by
                apply BitVec.eq_of_toNat_eq
                rw [bv_shr_ofNat_toNat _ 1 (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
              have hdep_bv : BitVec.ofNat 64 (rowDepth ri.val) + 0xffffffffffffffff#64 - BitVec.ofNat 64 k = BitVec.ofNat 64 dep := by
                have h1 : rowDepth ri.val = (rowDepth ri.val - 1) + 1 := by unfold rowDepth; split <;> decide
                have h2 : BitVec.ofNat 64 (rowDepth ri.val) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (rowDepth ri.val - 1) := by
                  conv_lhs => rw [h1]; exact bv_add_neg_one (by unfold rowDepth; split <;> decide)
                rw [h2, bv_ofNat_sub (by omega) (by unfold rowDepth; split <;> decide)]
              have hp16 : p < 16 := by omega
              -- `[279]` JAL `hash_merge_c` (`0x1184`)
              have hfjM : fetch signImage s6 = some (.base (.JAL .x1 (-3468#21))) := by
                rw [CodeAt.fetch_at codeAt_SG_bgs_build_owner 279 0xa74ff0ef#32 rfl s6 hs6_pc]; rfl
              have hstJM := Steps.of_jal_ra hfjM
              set s6a := (s6.setReg .x1 (s6.pc + 4#64)).setPC (s6.pc + signExtend21 (-3468#21)) with hs6a
              have hhm := hashMergeC_spec codeAt_SG_hash_merge_c s6a (by change s6.pc + _ = _; rw [hs6_pc]; decide)
                (w0BgsMerge ri.val ow dep p) (BitVec.ofNat 64 d.pos.val) eL.1 eR.1
                (by rw [hs6a, jal_getReg_ne _ _ _ (by decide), hs6, SymState.toState_getReg]
                    simp only [boSymMergePre.res, RegFile.get, E.eval, BinOp.eval,
                      hinv5.2.1, hinv5.2.2.1, hinv5.2.2.2.2.2.2.1, hs5_27, hs5_31, hdep_bv,
                      show (1#64 : Word).toNat % 64 = 1 from rfl, hshr1,
                      show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl,
                      show (20#64 : Word).toNat % 64 = 20 from rfl, show (23#64 : Word).toNat % 64 = 23 from rfl]
                    exact w0BgsMerge_rv64 ri ow dep p how (by omega) hp16)
                (by rw [hs6a, jal_getReg_ne _ _ _ (by decide), hs6, SymState.toState_getReg]; simp [boSymMergePre.res, RegFile.get, E.eval, hinv5.2.2.2.2.2.1])
                (by rw [hs6a, jal_getReg_ne _ _ _ (by decide), hs6, SymState.toState_getReg]
                    simp only [boSymMergePre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs5_27, hsh5,
                      bo_ostack_addr_fold0 k (by omega), BitVec.add_zero, hslot5.1])
                (by rw [hs6a, jal_getReg_ne _ _ _ (by decide), hs6, SymState.toState_getReg]
                    simp only [boSymMergePre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs5_27, hsh5,
                      bo_ostack_addr_fold8 k (by omega), hslot5.2.1])
                (by rw [hs6a, jal_getReg_ne _ _ _ (by decide), hs6, SymState.toState_getReg]
                    simp only [boSymMergePre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs5_27, hsh5,
                      bo_ostack_addr_fold16 k (by omega), hslot5.2.2])
                (by rw [hs6a, jal_getReg_ne _ _ _ (by decide), hs6, SymState.toState_getReg]; simp [boSymMergePre.res, RegFile.get, E.eval, hs5_24])
                (by rw [hs6a, jal_getReg_ne _ _ _ (by decide), hs6, SymState.toState_getReg]; simp [boSymMergePre.res, RegFile.get, E.eval, hs5_25])
                (by rw [hs6a, jal_getReg_ne _ _ _ (by decide), hs6, SymState.toState_getReg]; simp [boSymMergePre.res, RegFile.get, E.eval, hs5_26])
              refine (SimRun.bind_flat (SimRun.steps_then (hstMP.trans hstJM) hhm) (m₂ := 25) (fun s7 mAns c5 hP5 _ => by
                obtain ⟨c5', ⟨hs7_pc, hm0, hm8, hm16, hm24, hregM, hmemM, rfl⟩, _, hc5_eq⟩ := hP5
                have hs7_pc' : s7.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 280) := by rw [hs7_pc, hs6a, jal_getReg_x1, hs6_pc]; decide
                -- `[280]` JAL `hout_nodec` (`0x110c`)
                have hfjH : fetch signImage s7 = some (.base (.JAL .x1 (-3592#21))) := by
                  rw [CodeAt.fetch_at codeAt_SG_bgs_build_owner 280 0x9f8ff0ef#32 rfl s7 hs7_pc']; rfl
                have hstJH := Steps.of_jal_ra hfjH
                set s7a := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 (-3592#21)) with hs7a
                obtain ⟨s8, hstH, hs8_pc, hs8_10, hs8_11, hs8_12, hregH, hmemH⟩ :=
                  houtNodeC_spec codeAt_SG_hout_nodec s7a (by change s7.pc + _ = _; rw [hs7_pc']; decide) mAns hm0 hm8 hm16 hm24
                have hs8_pc' : s8.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 281) := by rw [hs8_pc, hs7a, jal_getReg_x1, hs7_pc']; decide
                -- `[281..285]` `(s8,s9,s10)=(a0,a1,a2), s11 += 1, bltu s11, s5, bo_stack_loop`
                have hstP := symRun_reloc boSymMergePost boIndepMergePost (boSub 281 5 boBlkMergePost rfl (by decide)) s8 hs8_pc'
                  (by simp [Result.obligs, boSymMergePost.res, Oblig.all])
                set t := boSymMergePost.res.st.toState s8 (boSymMergePost.res.pc.eval s8 + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 281)) - 0x1000#64)) with ht
                have hregP : RegsPreserved [.x24, .x25, .x26, .x27] s8 t := SymState.regsPreserved (by decide) s8 _
                have hmemP : ∀ a, t.getMem a = s8.getMem a := SymState.memEq_of_nil boMemNilMergePost s8 _
                have hreg5t : RegsPreserved boSubClob s5 t := fun r hr => by
                  rw [hregP r (fun hm => hr (reg_mem_of_subset rfl hm)), hregH r (fun hm => hr (reg_mem_of_subset rfl hm)),
                    hs7a, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
                    hregM r (fun hm => hr (reg_mem_of_subset rfl hm)), hs6a, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
                    hregMP r (fun hm => hr (reg_mem_of_subset rfl hm))]
                have hmem5t : MemEqOutside hashBufRange s5 t := fun a ha => by
                  rw [hmemP a, hmemH a, hs7a, jal_getMem, hmemM a ha, hs6a, jal_getMem, hmemMP a]
                have hs8_27 : s8.getReg .x27 = BitVec.ofNat 64 k := by
                  rw [hregH .x27 (by decide), hs7a, jal_getReg_ne _ _ _ (by decide), hregM .x27 (by decide),
                    hs6a, jal_getReg_ne _ _ _ (by decide), hregMP .x27 (by decide), hs5_27]
                have hs8_21 : s8.getReg .x21 = BitVec.ofNat 64 (rowDepth ri.val) := by
                  rw [hregH .x21 (by decide), hs7a, jal_getReg_ne _ _ _ (by decide), hregM .x21 (by decide),
                    hs6a, jal_getReg_ne _ _ _ (by decide), hregMP .x21 (by decide), hinv5.2.2.2.2.2.2.1]
                have hk1_add : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := bv_ofNat_add k 1
                have hcmp : (BitVec.ofNat 64 (k + 1)).ult (BitVec.ofNat 64 (rowDepth ri.val)) = decide (k + 1 < rowDepth ri.val) := by
                  rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
                have ht_pc : t.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * (if k + 1 < rowDepth ri.val then 174 else 286)) := by
                  rw [ht, SymState.toState_pc]
                  simp only [boSymMergePost.res, E.eval, BinOp.eval, CmpOp.eval, hs8_27, hs8_21, hk1_add, hcmp]
                  by_cases hlt : k + 1 < rowDepth ri.val <;> (simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; decide)
                have hmem1t : MemEqOutside (boSubWorkRanges ri active (k + 1)) s1 t := fun a ha => by
                  have hH := ha (0x1000, 0x1060) (by unfold boSubWorkRanges; cases active <;> simp)
                  have hS := ha (BO_SP_FRAME.toNat + 136, BO_SP_FRAME.toNat + 144) (by unfold boSubWorkRanges; cases active <;> simp)
                  have hO := ha (ADDR_OSTACK.toNat, ADDR_OSTACK.toNat + 32 * (k + 1)) (by unfold boSubWorkRanges; cases active <;> simp)
                  rw [hmem5t a (fun rng hrng => by simp [hashBufRange] at hrng; subst hrng; exact hH),
                    hmem5 a (fun rng hrng => by
                      split at hrng
                      · rename_i hdt; have hactT : active = true := hdoTapR_imp hdt
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                        rcases hrng with rfl | rfl | rfl
                        · have hE := ha (ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + (rowDepth ri.val - (k + 1))),
                              ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + rowDepth ri.val))
                            (by unfold boSubWorkRanges; simp [hactT])
                          have : dep = rowDepth ri.val - (k + 1) := by omega
                          omega
                        · exact hH
                        · exact hS
                      · simp only [List.mem_singleton] at hrng; subst hrng; exact hH),
                    hmem4 a (fun rng hrng => by
                      unfold boSubWorkRanges at hrng; cases hR : actR with
                      | false =>
                        simp only [hR, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
                        rcases hrng with rfl | rfl | rfl
                        · exact hH
                        · omega
                        · exact hS
                      | true =>
                        have hactT : active = true := hactR_imp hR
                        simp only [hR, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
                        rcases hrng with (hg | he) | (rfl | rfl | rfl)
                        · by_cases hrg : rowHasGuard ri.val = true
                          · simp only [hrg, ↓reduceIte, List.mem_singleton] at hg; subst hg
                            exact ha _ (by unfold boSubWorkRanges; simp [hactT, hrg])
                          · simp only [if_neg hrg, List.not_mem_nil] at hg
                        · by_cases hk0 : 0 < k
                          · simp only [hk0, ↓reduceIte, List.mem_singleton] at he; subst he
                            have hE := ha (ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + (rowDepth ri.val - (k + 1))),
                                ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + rowDepth ri.val))
                              (by unfold boSubWorkRanges; simp [hactT])
                            omega
                          · simp only [if_neg hk0, List.not_mem_nil] at he
                        · exact hH
                        · omega
                        · exact hS),
                    hmem13 a ha]
                have hmemSt : MemEqOutside (boSubWorkRanges ri active (k + 1)) s t := fun a ha => by
                  rw [hmem1t a ha, hmem1 a (fun rng hrng => by
                    have hH := ha (0x1000, 0x1060) (by unfold boSubWorkRanges; cases active <;> simp)
                    have hS := ha (BO_SP_FRAME.toNat + 136, BO_SP_FRAME.toNat + 144) (by unfold boSubWorkRanges; cases active <;> simp)
                    have hO := ha (ADDR_OSTACK.toNat, ADDR_OSTACK.toNat + 32 * (k + 1)) (by unfold boSubWorkRanges; cases active <;> simp)
                    unfold boSubWorkRanges at hrng; cases hL : actL with
                    | false =>
                      simp only [hL, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with rfl | rfl | rfl <;> omega
                    | true =>
                      have hactT : active = true := hactL_imp hL
                      simp only [hL, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with (hg | he) | (rfl | rfl | rfl)
                      · by_cases hrg : rowHasGuard ri.val = true
                        · simp only [hrg, ↓reduceIte, List.mem_singleton] at hg; subst hg
                          exact ha _ (by unfold boSubWorkRanges; simp [hactT, hrg])
                        · simp only [if_neg hrg, List.not_mem_nil] at hg
                      · by_cases hk0 : 0 < k
                        · simp only [hk0, ↓reduceIte, List.mem_singleton] at he; subst he
                          have hE := ha (ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + (rowDepth ri.val - (k + 1))),
                              ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + rowDepth ri.val))
                            (by unfold boSubWorkRanges; simp [hactT])
                          omega
                        · simp only [if_neg hk0, List.not_mem_nil] at he
                      · exact hH
                      · omega
                      · exact hS)]
                let finalRes : BgsOwnerRes := {
                  root := loNodeC mAns,
                  guard := if bgsRoundLf d ri < (2 * p + 1) * 2 ^ k then resL.guard else resR.guard,
                  edges := fun j =>
                    if j.val = dep then
                      if (bgsRoundLf d ri / 2 ^ k) ^^^ 1 = 2 * p then eL.2 else eR.2
                    else if bgsRoundLf d ri < (2 * p + 1) * 2 ^ k then resL.edges j else resR.edges j
                }
                refine (SimRun.of_steps_val finalRes ((hstJH.trans hstH).trans hstP)).conseq (by simp only [boSymMergePost.res]; decide) ?_
                rintro t' res' c0 ⟨rfl, rfl, rfl⟩ _
                refine ⟨ht_pc,
                  by rw [hregP .x23 (by decide), hregH .x23 (by decide), hs7a, jal_getReg_ne _ _ _ (by decide),
                       hregM .x23 (by decide), hs6a, jal_getReg_ne _ _ _ (by decide), hregMP .x23 (by decide), hs5_23]
                     congr 1; rw [hpow2]; ring_nf,
                  by simp only [ht, SymState.toState_getReg, boSymMergePost.res, RegFile.get, E.eval, hs8_10, finalRes],
                  by simp only [ht, SymState.toState_getReg, boSymMergePost.res, RegFile.get, E.eval, hs8_11, finalRes],
                  by simp only [ht, SymState.toState_getReg, boSymMergePost.res, RegFile.get, E.eval, hs8_12, finalRes],
                  by rw [ht, SymState.toState_getReg]; simp only [boSymMergePost.res, RegFile.get, E.eval, BinOp.eval, hs8_27, hk1_add],
                  ?_, ?_,
                  fun r hr => by rw [hreg5t r hr, hreg5 r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg4 r hr, hreg13 r hr, hreg1 r hr],
                  hmemSt,
                  by rw [hc3_eq, hc5_eq]; simp only [ExecCost.add, boSymPush.res, boSymLfNext.res, boSymMergePre.res, boSymMergePost.res] at hc1_st hc2_st hc3_st hc4_st ⊢; simp only [boSubSteps]; omega,
                  by rw [hc3_eq, hc5_eq]; simp only [ExecCost.add, boSymPush.res, boSymLfNext.res, boSymMergePre.res, boSymMergePost.res, ORACLE_QUERY_RISCV_CYCLES] at hc1_cyc hc2_cyc hc3_cyc hc4_cyc ⊢; simp only [boSubCycles]; omega,
                  by rw [hc3_eq, hc5_eq]; simp only [ExecCost.add, hc1_blk, hc2_blk, hc3_blk, hc4_blk, bgsSubBlocks]; omega⟩
                · -- Guard `NarrNodeC`
                  intro htapT hrg hlo hhi
                  have hge1 : 1 ≤ bgsEdgeBase ri := by fin_cases ri <;> simp [rowHasGuard, bgsEdgeBase] at hrg ⊢
                  have hltG : bgsEdgeBase ri - 1 < 178 := by omega
                  dsimp only [finalRes]
                  by_cases hlt : bgsRoundLf d ri < (2 * p + 1) * 2 ^ k
                  · rw [if_pos hlt]
                    have hn1 := hgn1 htapT hrg (by rw [← hLstart]; exact hlo) hlt
                    have hactRF : actR = false := by
                      simp only [hactR_def, Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
                    have hn2 : NarrNodeC s2 (bgsEdgeBase ri - 1) resL.guard := narrNodeC_of_memEqOutside hn1 hmem2 hltG (fun rng hrng => by
                      split at hrng <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                      · rcases hrng with rfl | rfl | rfl
                        · right; omega
                        · left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega
                        · right; simp only [ADDR_NARR, BO_SP_FRAME, BitVec.toNat_ofNat]; omega
                      · rcases hrng with rfl; left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
                    have hn3 : NarrNodeC s3 (bgsEdgeBase ri - 1) resL.guard :=
                      narrNodeC_of_memEqOutside (narrNodeC_of_memEqOutside hn2 hmemPush hltG (fun rng hrng => by
                        simp only [List.mem_singleton] at hrng; subst hrng; left; simp only [ADDR_NARR, ADDR_OSTACK, BitVec.toNat_ofNat]; omega))
                        (fun a _ => hmemLN a) (ranges := []) hltG (fun _ h => by cases h)
                    have hn4 : NarrNodeC s4 (bgsEdgeBase ri - 1) resL.guard := narrNodeC_of_memEqOutside hn3 hmem4 hltG (fun rng hrng => by
                      unfold boSubWorkRanges at hrng; simp only [hactRF, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with rfl | rfl | rfl
                      · left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega
                      · left; simp only [ADDR_NARR, ADDR_OSTACK, BitVec.toNat_ofNat]; omega
                      · right; simp only [ADDR_NARR, BO_SP_FRAME, BitVec.toNat_ofNat]; omega)
                    have hn5 : NarrNodeC s5 (bgsEdgeBase ri - 1) resL.guard := narrNodeC_of_memEqOutside hn4 hmem5 hltG (fun rng hrng => by
                      split at hrng <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                      · rcases hrng with rfl | rfl | rfl
                        · right; omega
                        · left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega
                        · right; simp only [ADDR_NARR, BO_SP_FRAME, BitVec.toNat_ofNat]; omega
                      · rcases hrng with rfl; left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
                    exact narrNodeC_of_memEqOutside hn5 hmem5t hltG (fun rng hrng => by
                      simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
                  · rw [if_neg hlt]
                    have hhiR : bgsRoundLf d ri < (2 * p + 1 + 1) * 2 ^ k := by
                      rw [show (2 * p + 1 + 1) * 2 ^ k = (p + 1) * 2 ^ (k + 1) by rw [hpow2]; ring]; exact hhi
                    have hn4 := hgn4 htapT hrg (by omega) hhiR
                    have hn5 : NarrNodeC s5 (bgsEdgeBase ri - 1) resR.guard := narrNodeC_of_memEqOutside hn4 hmem5 hltG (fun rng hrng => by
                      split at hrng <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                      · rcases hrng with rfl | rfl | rfl
                        · right; omega
                        · left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega
                        · right; simp only [ADDR_NARR, BO_SP_FRAME, BitVec.toNat_ofNat]; omega
                      · rcases hrng with rfl; left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
                    exact narrNodeC_of_memEqOutside hn5 hmem5t hltG (fun rng hrng => by
                      simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
                · -- Edges `NarrNodeC`
                  intro htapT hlo hhi j hj1 hj2
                  obtain ⟨hxL, hxR⟩ := nat_div_xor1_eq (bgsRoundLf d ri) k p hlo hhi
                  have hltJ : bgsEdgeBase ri + j.val < 178 := by omega
                  dsimp only [finalRes]
                  by_cases hjd : j.val = dep
                  · rw [if_pos hjd]
                    by_cases hlt : bgsRoundLf d ri < (2 * p + 1) * 2 ^ k
                    · have hsib := hxL hlt
                      rw [if_neg (by omega : ¬ (bgsRoundLf d ri / 2 ^ k) ^^^ 1 = 2 * p), hjd]
                      have hn5 := hen5 (by simp [htapT, hsib])
                      exact narrNodeC_of_memEqOutside hn5 hmem5t (by omega) (fun rng hrng => by
                        simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
                    · have hsib := hxR hlt
                      rw [if_pos hsib, hjd]
                      have hn2 := hen2 (by simp [htapT, hsib])
                      have hneR : ¬ (2 * p + 1 = (bgsRoundLf d ri / 2 ^ k) ^^^ 1) := by omega
                      have hn3 : NarrNodeC s3 (bgsEdgeBase ri + dep) eL.2 :=
                        narrNodeC_of_memEqOutside (narrNodeC_of_memEqOutside hn2 hmemPush (by omega) (fun rng hrng => by
                          simp only [List.mem_singleton] at hrng; subst hrng; left; simp only [ADDR_NARR, ADDR_OSTACK, BitVec.toNat_ofNat]; omega))
                          (fun a _ => hmemLN a) (ranges := []) (by omega) (fun _ h => by cases h)
                      have hn4 : NarrNodeC s4 (bgsEdgeBase ri + dep) eL.2 := narrNodeC_of_memEqOutside hn3 hmem4 (by omega) (fun rng hrng => by
                        unfold boSubWorkRanges at hrng; cases hR : actR with
                        | false =>
                          simp only [hR, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
                          rcases hrng with rfl | rfl | rfl
                          · left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega
                          · left; simp only [ADDR_NARR, ADDR_OSTACK, BitVec.toNat_ofNat]; omega
                          · right; simp only [ADDR_NARR, BO_SP_FRAME, BitVec.toNat_ofNat]; omega
                        | true =>
                          simp only [hR, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
                          rcases hrng with (hg | he) | (rfl | rfl | rfl)
                          · by_cases hrg : rowHasGuard ri.val = true
                            · simp only [hrg, ↓reduceIte, List.mem_singleton] at hg; subst hg; left; omega
                            · simp only [if_neg hrg, List.not_mem_nil] at hg
                          · by_cases hk0 : 0 < k
                            · simp only [hk0, ↓reduceIte, List.mem_singleton] at he; subst he; right; omega
                            · simp only [if_neg hk0, List.not_mem_nil] at he
                          · left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega
                          · left; simp only [ADDR_NARR, ADDR_OSTACK, BitVec.toNat_ofNat]; omega
                          · right; simp only [ADDR_NARR, BO_SP_FRAME, BitVec.toNat_ofNat]; omega)
                      have hn5 : NarrNodeC s5 (bgsEdgeBase ri + dep) eL.2 := narrNodeC_of_memEqOutside hn4 hmem5 (by omega) (fun rng hrng => by
                        simp only [htapT, hneR, Bool.true_and, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hrng
                        subst hrng; left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
                      exact narrNodeC_of_memEqOutside hn5 hmem5t (by omega) (fun rng hrng => by
                        simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
                  · rw [if_neg hjd]
                    have hj1' : rowDepth ri.val - k ≤ j.val := by omega
                    by_cases hlt : bgsRoundLf d ri < (2 * p + 1) * 2 ^ k
                    · rw [if_pos hlt]
                      have hn1 := hed1 htapT (by rw [← hLstart]; exact hlo) hlt j hj1' hj2
                      have hactRF : actR = false := by
                        simp only [hactR_def, Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
                      have hn2 : NarrNodeC s2 (bgsEdgeBase ri + j.val) (resL.edges j) := narrNodeC_of_memEqOutside hn1 hmem2 hltJ (fun rng hrng => by
                        split at hrng <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                        · rcases hrng with rfl | rfl | rfl
                          · left; omega
                          · left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega
                          · right; simp only [ADDR_NARR, BO_SP_FRAME, BitVec.toNat_ofNat]; omega
                        · rcases hrng with rfl; left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
                      have hn3 : NarrNodeC s3 (bgsEdgeBase ri + j.val) (resL.edges j) :=
                        narrNodeC_of_memEqOutside (narrNodeC_of_memEqOutside hn2 hmemPush hltJ (fun rng hrng => by
                          simp only [List.mem_singleton] at hrng; subst hrng; left; simp only [ADDR_NARR, ADDR_OSTACK, BitVec.toNat_ofNat]; omega))
                          (fun a _ => hmemLN a) (ranges := []) hltJ (fun _ h => by cases h)
                      have hn4 : NarrNodeC s4 (bgsEdgeBase ri + j.val) (resL.edges j) := narrNodeC_of_memEqOutside hn3 hmem4 hltJ (fun rng hrng => by
                        unfold boSubWorkRanges at hrng; simp only [hactRF, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
                        rcases hrng with rfl | rfl | rfl
                        · left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega
                        · left; simp only [ADDR_NARR, ADDR_OSTACK, BitVec.toNat_ofNat]; omega
                        · right; simp only [ADDR_NARR, BO_SP_FRAME, BitVec.toNat_ofNat]; omega)
                      have hn5 : NarrNodeC s5 (bgsEdgeBase ri + j.val) (resL.edges j) := narrNodeC_of_memEqOutside hn4 hmem5 hltJ (fun rng hrng => by
                        split at hrng <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                        · rcases hrng with rfl | rfl | rfl
                          · left; omega
                          · left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega
                          · right; simp only [ADDR_NARR, BO_SP_FRAME, BitVec.toNat_ofNat]; omega
                        · rcases hrng with rfl; left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
                      exact narrNodeC_of_memEqOutside hn5 hmem5t hltJ (fun rng hrng => by
                        simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
                    · rw [if_neg hlt]
                      have hhiR : bgsRoundLf d ri < (2 * p + 1 + 1) * 2 ^ k := by
                        rw [show (2 * p + 1 + 1) * 2 ^ k = (p + 1) * 2 ^ (k + 1) by rw [hpow2]; ring]; exact hhi
                      have hn4 := hed4 htapT (by omega) hhiR j hj1' hj2
                      have hn5 : NarrNodeC s5 (bgsEdgeBase ri + j.val) (resR.edges j) := narrNodeC_of_memEqOutside hn4 hmem5 hltJ (fun rng hrng => by
                        split at hrng <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                        · rcases hrng with rfl | rfl | rfl
                          · left; omega
                          · left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega
                          · right; simp only [ADDR_NARR, BO_SP_FRAME, BitVec.toNat_ofNat]; omega
                        · rcases hrng with rfl; left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
                      exact narrNodeC_of_memEqOutside hn5 hmem5t hltJ (fun rng hrng => by
                        simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega))).conseq
                (by simp only [boSymMergePre.res]; omega) (fun _ _ _ h _ => h)))).conseq
            (by simp only [boSymPush.res, boSymLfNext.res]; omega) (fun _ _ _ h _ => h))).conseq
          (by omega) (fun _ _ _ h _ => h))).conseq
      (by simp only [boSubSteps]; omega) (fun _ _ _ h _ => h)

/-- Full specification of `bgs_build_owner` (`SG_CODE_bgs_build_owner`, `0x1a88#64`, 307 insns). -/
theorem bgsBuildOwner_spec (skSeed : Node) (d : HMsgDecoded) (ri : Fin 12) (ow : Nat)
    (how : ow < 256) (nextBuf : Word) (hbuf : nextBuf = ADDR_ROW_A ∨ nextBuf = ADDR_ROW_B)
    (nextRow : Nat → NodeC) (tap : Bool) (s : MachineState)
    (hpc : s.pc = SG_BO_BASE) (hsp : s.getReg .x2 = BS_SP_FRAME)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 ri.val)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 ow)
    (ha2 : s.getReg .x12 = nextBuf)
    (ha3 : s.getReg .x13 = if tap then 1#64 else 0#64)
    (hsk : SkSeedInMem s skSeed) (hro : RodataAt s) (hdec : DecodedInMem s d)
    (hrow : ri.val ≠ 11 → RowBufHolds s nextBuf 256 nextRow) :
    SimRun signImage s
      (bgsBuildOwnerIdeal skSeed (BitVec.ofNat 64 d.pos.val) ri ow
        (boLeafNext ri ow nextRow) tap (bgsRoundLf d ri) (bgsRoundDig d ri))
      25000
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = res.root.1 ∧
        t.getReg .x11 = res.root.2.1.zeroExtend 64 ∧
        t.getReg .x12 = quint64 res.root.2.2 ∧
        (tap = true → rowHasGuard ri.val = true → NarrNodeC t (bgsEdgeBase ri - 1) res.guard) ∧
        (tap = true → ∀ j : Fin 4, j.val < rowDepth ri.val → NarrNodeC t (bgsEdgeBase ri + j.val) (res.edges j)) ∧
        RegsPreserved bgsBuildOwnerClob s t ∧
        MemEqOutside (bgsBuildOwnerMemRanges ri tap) s t ∧
        c.steps ≤ 25000 ∧
        c.cycles ≤ 120000 ∧
        c.blocks = bgsOwnerBlocks ri) := by
  rw [bgsBuildOwnerIdeal_eq]
  -- `[0..13]` Prologue part 1 (stack alloc + 13 `sd` saves) + `[14..24]` Prologue part 2 (`ld ADDR_POS`, init, `bne`)
  have hstProl1 := symRun_reloc boSymProl1 boIndepProl1 (boSub 0 14 boBlkProl1 rfl (by decide)) s hpc
    (by simp only [Result.obligs, boSymProl1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp, BitVec.add_zero]; decide)
  set s0 := boSymProl1.res.st.toState s (boSymProl1.res.pc.eval s + (SG_BO_BASE - 0x1000#64)) with hs0
  have hs0_pc : s0.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 14) := by rw [hs0, SymState.toState_pc]; simp only [boSymProl1.res, E.eval]; decide
  have hregProl1 : RegsPreserved [.x2] s s0 := SymState.regsPreserved (by decide) s _
  have hmemProl : MemEqOutside [(BO_SP_FRAME.toNat, BO_SP_FRAME.toNat + 104)] s s0 := by
    rw [hs0]; apply SymState.memEqOutside s _
    intro kv hkv a ha; have h0 := ha (BO_SP_FRAME.toNat, BO_SP_FRAME.toNat + 104) (by simp)
    simp only [boSymProl1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; subst heq; simp only [Addr.eval, E.eval, BinOp.eval, hsp, BS_SP_FRAME, BO_SP_FRAME, BitVec.add_zero] at h0; revert h0; decide)
  have hstProl2 := symRun_reloc boSymProl2 boIndepProl2 (boSub 14 11 boBlkProl2 rfl (by decide)) s0 hs0_pc
    (by simp [Result.obligs, boSymProl2.res, Oblig.all])
  set s1 := boSymProl2.res.st.toState s0 (boSymProl2.res.pc.eval s0 + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 14)) - 0x1000#64)) with hs1
  have hregProl2 : RegsPreserved [.x5, .x8, .x9, .x18, .x19, .x20, .x21, .x22] s0 s1 := SymState.regsPreserved (by decide) s0 _
  have hmemProl2 : ∀ a, s1.getMem a = s0.getMem a := SymState.memEq_of_nil boMemNilProl2 s0 _
  have hstProl := hstProl1.trans hstProl2
  have hregProl : RegsPreserved [.x2, .x5, .x8, .x9, .x18, .x19, .x20, .x21, .x22] s s1 := fun r hr =>
    (hregProl2 r (fun hm => hr (reg_mem_of_subset rfl hm))).trans (hregProl1 r (fun hm => hr (reg_mem_of_subset rfl hm)))
  have hmemProl01 : MemEqOutside [(BO_SP_FRAME.toNat, BO_SP_FRAME.toNat + 104)] s s1 := fun a ha =>
    (hmemProl2 a).trans (hmemProl a ha)
  have hs0_sp : s0.getReg .x2 = BO_SP_FRAME := by simp [hs0, boSymProl1.res, RegFile.get, E.eval, BinOp.eval, hsp, BS_SP_FRAME, BO_SP_FRAME]
  have hs1_sp : s1.getReg .x2 = BO_SP_FRAME := (hregProl2 .x2 (by decide)).trans hs0_sp
  have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 ri.val := by simp [hs1, boSymProl2.res, RegFile.get, E.eval, hregProl1 .x10 (by decide), ha0]
  have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 ow := by simp [hs1, boSymProl2.res, RegFile.get, E.eval, hregProl1 .x11 (by decide), ha1]
  have hs1_18 : s1.getReg .x18 = nextBuf := by simp [hs1, boSymProl2.res, RegFile.get, E.eval, hregProl1 .x12 (by decide), ha2]
  have hs1_19 : s1.getReg .x19 = if tap then 1#64 else 0#64 := by simp [hs1, boSymProl2.res, RegFile.get, E.eval, hregProl1 .x13 (by decide), ha3]
  have hs1_20 : s1.getReg .x20 = BitVec.ofNat 64 d.pos.val := by
    rw [hs1, SymState.toState_getReg]
    simp only [boSymProl2.res, RegFile.get, E.eval, Addr.eval, show (4352#64 : Word) = ADDR_POS from rfl, BitVec.add_zero]
    rw [hmemProl ADDR_POS (fun rng hrng => by simp at hrng; subst hrng; left; decide), hdec.1]
  have hs1_21 : s1.getReg .x21 = 4#64 := by simp [hs1, boSymProl2.res, RegFile.get, E.eval]
  have hs1_22 : s1.getReg .x22 = 1#64 := by simp [hs1, boSymProl2.res, RegFile.get, E.eval]
  have hs1_5 : s1.getReg .x5 = 0#64 := by simp [hs1, boSymProl2.res, RegFile.get, E.eval]
  have hs1_saved : ∀ (off : Nat) (r : Reg),
      (off = 0 ∧ r = .x1) ∨ (off = 8 ∧ r = .x8) ∨ (off = 16 ∧ r = .x9) ∨ (off = 24 ∧ r = .x18) ∨
      (off = 32 ∧ r = .x19) ∨ (off = 40 ∧ r = .x20) ∨ (off = 48 ∧ r = .x21) ∨ (off = 56 ∧ r = .x22) ∨
      (off = 64 ∧ r = .x23) ∨ (off = 72 ∧ r = .x24) ∨ (off = 80 ∧ r = .x25) ∨ (off = 88 ∧ r = .x26) ∨
      (off = 96 ∧ r = .x27) →
      s1.getMem (BO_SP_FRAME + BitVec.ofNat 64 off) = s.getReg r := fun off r h => by
    rw [hmemProl2]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (rw [hs0, SymState.toState_getMem]; simp [boSymProl1.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, BS_SP_FRAME, BO_SP_FRAME])
  -- `[25..44]` Meta dispatch -> `[45]` (`bo_meta_done`)
  have hMeta : ∃ stM s2, stM ≤ 10 ∧ Steps signImage s1 stM stM s2 ∧
      s2.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 45) ∧
      s2.getReg .x21 = BitVec.ofNat 64 (rowDepth ri.val) ∧
      s2.getReg .x22 = BitVec.ofNat 64 (bgsShape ri).val ∧
      s2.getReg .x5 = (if rowHasGuard ri.val then 1#64 else 0#64) ∧
      s2.getReg .x6 = BitVec.ofNat 64 (bgsEdgeBase ri) ∧
      RegsPreserved [.x5, .x6, .x7, .x21, .x22] s1 s2 ∧ (∀ a, s2.getMem a = s1.getMem a) := by
    by_cases hr0 : ri.val = 0
    · have hs1_pc : s1.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 25) := by
        rw [hs1, SymState.toState_pc]; simp only [boSymProl2.res, E.eval, CmpOp.eval, bne, hregProl1 .x10 (by decide), ha0, hr0]; decide
      have hstM0 := symRun_reloc boSymMeta0 boIndepMeta0 (boSub 25 3 boBlkMeta0 rfl (by decide)) s1 hs1_pc
        (by simp [Result.obligs, boSymMeta0.res, Oblig.all])
      set s2 := boSymMeta0.res.st.toState s1 (boSymMeta0.res.pc.eval s1 + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 25)) - 0x1000#64)) with hs2
      have hregM0 : RegsPreserved [.x6, .x22] s1 s2 := SymState.regsPreserved (by decide) s1 _
      refine ⟨3, s2, by decide, Steps.of_eq hstM0 (by simp [boSymMeta0.res]) (by simp [boSymMeta0.res]),
        by rw [hs2, SymState.toState_pc]; simp only [boSymMeta0.res, E.eval]; decide,
        by rw [hregM0 .x21 (by decide), hs1_21, show rowDepth ri.val = 4 by simp [rowDepth, hr0]],
        by simp [hs2, boSymMeta0.res, RegFile.get, E.eval, bgsShape, hr0],
        by rw [hregM0 .x5 (by decide), hs1_5]; simp [rowHasGuard, hr0],
        by simp [hs2, boSymMeta0.res, RegFile.get, E.eval, bgsEdgeBase, hr0],
        hregM0.mono (fun _ h => reg_mem_of_subset rfl h), SymState.memEq_of_nil boMemNilMeta0 s1 _⟩
    · have hne0 : (BitVec.ofNat 64 ri.val != 0#64) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h; have hto := congrArg BitVec.toNat h; have hri := ri.isLt
        rw [bv_ofNat_toNat_of_lt (by omega)] at hto; exact hr0 hto
      have hs1_pc : s1.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 28) := by
        rw [hs1, SymState.toState_pc]; simp only [boSymProl2.res, E.eval, CmpOp.eval, hregProl1 .x10 (by decide), ha0, hne0, ↓reduceIte]; decide
      have hstC5 := symRun_reloc boSymChk5 boIndepChk5 (boSub 28 2 boBlkChk5 rfl (by decide)) s1 hs1_pc
        (by simp [Result.obligs, boSymChk5.res, Oblig.all])
      set s1a := boSymChk5.res.st.toState s1 (boSymChk5.res.pc.eval s1 + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)) with hs1a
      have hregC5 : RegsPreserved [.x7] s1 s1a := SymState.regsPreserved (by decide) s1 _
      have hmemC5 : ∀ a, s1a.getMem a = s1.getMem a := SymState.memEq_of_nil boMemNilChk5 s1 _
      by_cases hr5 : ri.val = 5
      · have hs1a_pc : s1a.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 30) := by
          rw [hs1a, SymState.toState_pc]; simp only [boSymChk5.res, E.eval, CmpOp.eval, bne, hs1_8, hr5]; decide
        have hstM5 := symRun_reloc boSymMeta5 boIndepMeta5 (boSub 30 4 boBlkMeta5 rfl (by decide)) s1a hs1a_pc
          (by simp [Result.obligs, boSymMeta5.res, Oblig.all])
        set s2 := boSymMeta5.res.st.toState s1a (boSymMeta5.res.pc.eval s1a + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 30)) - 0x1000#64)) with hs2
        have hregM5 : RegsPreserved [.x5, .x6, .x22] s1a s2 := SymState.regsPreserved (by decide) s1a _
        refine ⟨6, s2, by decide, Steps.of_eq (hstC5.trans hstM5) (by simp [boSymChk5.res, boSymMeta5.res]) (by simp [boSymChk5.res, boSymMeta5.res]),
          by rw [hs2, SymState.toState_pc]; simp only [boSymMeta5.res, E.eval]; decide,
          by rw [hregM5 .x21 (by decide), hregC5 .x21 (by decide), hs1_21, show rowDepth ri.val = 4 by simp [rowDepth, hr5]],
          by simp [hs2, boSymMeta5.res, RegFile.get, E.eval, bgsShape, hr0, hr5],
          by simp [hs2, boSymMeta5.res, RegFile.get, E.eval, rowHasGuard, hr5],
          by simp [hs2, boSymMeta5.res, RegFile.get, E.eval, bgsEdgeBase, hr0, hr5],
          hregC5.trans hregM5 (fun _ h => reg_mem_of_subset rfl h) (fun _ h => reg_mem_of_subset rfl h),
          fun a => (SymState.memEq_of_nil boMemNilMeta5 s1a _ a).trans (hmemC5 a)⟩
      · have hne5 : (BitVec.ofNat 64 ri.val != 5#64) = true := by
          simp only [bne_iff_ne, ne_eq]; intro h; have hto := congrArg BitVec.toNat h; have hri := ri.isLt
          rw [bv_ofNat_toNat_of_lt (by omega)] at hto; exact hr5 hto
        have hs1a_pc : s1a.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 34) := by
          rw [hs1a, SymState.toState_pc]; simp only [boSymChk5.res, E.eval, CmpOp.eval, hs1_8, hne5, ↓reduceIte]; decide
        have hstC11 := symRun_reloc boSymChk11 boIndepChk11 (boSub 34 2 boBlkChk11 rfl (by decide)) s1a hs1a_pc
          (by simp [Result.obligs, boSymChk11.res, Oblig.all])
        set s1b := boSymChk11.res.st.toState s1a (boSymChk11.res.pc.eval s1a + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 34)) - 0x1000#64)) with hs1b
        have hregC11 : RegsPreserved [.x7] s1a s1b := SymState.regsPreserved (by decide) s1a _
        have hmemC11 : ∀ a, s1b.getMem a = s1a.getMem a := SymState.memEq_of_nil boMemNilChk11 s1a _
        have hs1a_8 : s1a.getReg .x8 = BitVec.ofNat 64 ri.val := by rw [hregC5 .x8 (by decide), hs1_8]
        by_cases hr11 : ri.val = 11
        · have hs1b_pc : s1b.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 36) := by
            rw [hs1b, SymState.toState_pc]; simp only [boSymChk11.res, E.eval, CmpOp.eval, bne, hs1a_8, hr11]; decide
          have hstM11 := symRun_reloc boSymMeta11 boIndepMeta11 (boSub 36 5 boBlkMeta11 rfl (by decide)) s1b hs1b_pc
            (by simp [Result.obligs, boSymMeta11.res, Oblig.all])
          set s2 := boSymMeta11.res.st.toState s1b (boSymMeta11.res.pc.eval s1b + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 36)) - 0x1000#64)) with hs2
          have hregM11 : RegsPreserved [.x5, .x6, .x21, .x22] s1b s2 := SymState.regsPreserved (by decide) s1b _
          refine ⟨9, s2, by decide, Steps.of_eq ((hstC5.trans hstC11).trans hstM11) (by simp [boSymChk5.res, boSymChk11.res, boSymMeta11.res]) (by simp [boSymChk5.res, boSymChk11.res, boSymMeta11.res]),
            by rw [hs2, SymState.toState_pc]; simp only [boSymMeta11.res, E.eval]; decide,
            by simp [hs2, boSymMeta11.res, RegFile.get, E.eval, rowDepth, hr11],
            by simp [hs2, boSymMeta11.res, RegFile.get, E.eval, bgsShape, hr0, hr5, hr11],
            by simp [hs2, boSymMeta11.res, RegFile.get, E.eval, rowHasGuard, hr11],
            by simp [hs2, boSymMeta11.res, RegFile.get, E.eval, bgsEdgeBase, hr0, hr5, hr11],
            fun r hr => by rw [hregM11 r (fun hm => hr (reg_mem_of_subset rfl hm)), hregC11 r (fun hm => hr (reg_mem_of_subset rfl hm)), hregC5 r (fun hm => hr (reg_mem_of_subset rfl hm))],
            fun a => (SymState.memEq_of_nil boMemNilMeta11 s1b _ a).trans ((hmemC11 a).trans (hmemC5 a))⟩
        · have hne11 : (BitVec.ofNat 64 ri.val != 11#64) = true := by
            simp only [bne_iff_ne, ne_eq]; intro h; have hto := congrArg BitVec.toNat h; have hri := ri.isLt
            rw [bv_ofNat_toNat_of_lt (by omega)] at hto; exact hr11 hto
          have hs1b_pc : s1b.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 41) := by
            rw [hs1b, SymState.toState_pc]; simp only [boSymChk11.res, E.eval, CmpOp.eval, hs1a_8, hne11, ↓reduceIte]; decide
          have hs1b_8 : s1b.getReg .x8 = BitVec.ofNat 64 ri.val := by rw [hregC11 .x8 (by decide), hs1a_8]
          have hstGL := symRun_reloc boSymMetaGL boIndepMetaGL (boSub 41 3 boBlkMetaGL rfl (by decide)) s1b hs1b_pc
            (by simp [Result.obligs, boSymMetaGL.res, Oblig.all])
          set s1c := boSymMetaGL.res.st.toState s1b (boSymMetaGL.res.pc.eval s1b + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 41)) - 0x1000#64)) with hs1c
          have hregGL : RegsPreserved [.x6, .x7] s1b s1c := SymState.regsPreserved (by decide) s1b _
          have hmemGL : ∀ a, s1c.getMem a = s1b.getMem a := SymState.memEq_of_nil boMemNilMetaGL s1b _
          have hsh2 : BitVec.ofNat 64 ri.val <<< 2 = BitVec.ofNat 64 (4 * ri.val) := by
            apply BitVec.eq_of_toNat_eq; have := ri.isLt
            rw [bv_shl_ofNat_toNat ri.val 2 (by decide) (by omega), bv_ofNat_toNat_of_lt (by omega)]; ring
          have hcmp5 : (BitVec.ofNat 64 ri.val).ult 5#64 = decide (ri.val < 5) := by
            rw [bv_ult_eq]; have := ri.isLt; rw [bv_ofNat_toNat_of_lt (by omega)]; rfl
          by_cases hlt5 : ri.val < 5
          · refine ⟨7, s1c, by decide, Steps.of_eq ((hstC5.trans hstC11).trans hstGL) (by simp [boSymChk5.res, boSymChk11.res, boSymMetaGL.res]) (by simp [boSymChk5.res, boSymChk11.res, boSymMetaGL.res]),
              by rw [hs1c, SymState.toState_pc]; simp only [boSymMetaGL.res, E.eval, CmpOp.eval, hs1b_8, hcmp5, hlt5, decide_true, ↓reduceIte]; decide,
              by rw [hregGL .x21 (by decide), hregC11 .x21 (by decide), hregC5 .x21 (by decide), hs1_21, show rowDepth ri.val = 4 by simp [rowDepth, hr11]],
              by rw [hregGL .x22 (by decide), hregC11 .x22 (by decide), hregC5 .x22 (by decide), hs1_22]; simp [bgsShape, hr0, hr5, hr11],
              by rw [hregGL .x5 (by decide), hregC11 .x5 (by decide), hregC5 .x5 (by decide), hs1_5]; simp [rowHasGuard, hr5, hr11],
              by rw [hs1c, SymState.toState_getReg]; simp only [boSymMetaGL.res, RegFile.get, E.eval, BinOp.eval, hs1b_8, show (2#64 : Word).toNat % 64 = 2 from rfl, hsh2, bgsEdgeBase, hr0, hr5, hr11, hlt5, ↓reduceIte],
              fun r hr => by rw [hregGL r (fun hm => hr (reg_mem_of_subset rfl hm)), hregC11 r (fun hm => hr (reg_mem_of_subset rfl hm)), hregC5 r (fun hm => hr (reg_mem_of_subset rfl hm))],
              fun a => (hmemGL a).trans ((hmemC11 a).trans (hmemC5 a))⟩
          · have hs1c_pc : s1c.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 44) := by
              rw [hs1c, SymState.toState_pc]; simp only [boSymMetaGL.res, E.eval, CmpOp.eval, hs1b_8, hcmp5, hlt5, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
            have hstGL1 := symRun_reloc boSymMetaGL1 boIndepMetaGL1 (boSub 44 1 boBlkMetaGL1 rfl (by decide)) s1c hs1c_pc
              (by simp [Result.obligs, boSymMetaGL1.res, Oblig.all])
            set s2 := boSymMetaGL1.res.st.toState s1c (boSymMetaGL1.res.pc.eval s1c + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 44)) - 0x1000#64)) with hs2
            have hregGL1 : RegsPreserved [.x6] s1c s2 := SymState.regsPreserved (by decide) s1c _
            have hs1c_6 : s1c.getReg .x6 = BitVec.ofNat 64 (4 * ri.val) := by
              rw [hs1c, SymState.toState_getReg]; simp only [boSymMetaGL.res, RegFile.get, E.eval, BinOp.eval, hs1b_8, show (2#64 : Word).toNat % 64 = 2 from rfl, hsh2]
            refine ⟨8, s2, by decide, Steps.of_eq (((hstC5.trans hstC11).trans hstGL).trans hstGL1) (by simp [boSymChk5.res, boSymChk11.res, boSymMetaGL.res, boSymMetaGL1.res]) (by simp [boSymChk5.res, boSymChk11.res, boSymMetaGL.res, boSymMetaGL1.res]),
              by rw [hs2, SymState.toState_pc]; simp only [boSymMetaGL1.res, E.eval]; decide,
              by rw [hregGL1 .x21 (by decide), hregGL .x21 (by decide), hregC11 .x21 (by decide), hregC5 .x21 (by decide), hs1_21, show rowDepth ri.val = 4 by simp [rowDepth, hr11]],
              by rw [hregGL1 .x22 (by decide), hregGL .x22 (by decide), hregC11 .x22 (by decide), hregC5 .x22 (by decide), hs1_22]; simp [bgsShape, hr0, hr5, hr11],
              by rw [hregGL1 .x5 (by decide), hregGL .x5 (by decide), hregC11 .x5 (by decide), hregC5 .x5 (by decide), hs1_5]; simp [rowHasGuard, hr5, hr11],
              by rw [hs2, SymState.toState_getReg]; simp only [boSymMetaGL1.res, RegFile.get, E.eval, BinOp.eval, hs1c_6, bv_ofNat_add, bgsEdgeBase, hr0, hr5, hr11, hlt5, ↓reduceIte],
              fun r hr => by rw [hregGL1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hregGL r (fun hm => hr (reg_mem_of_subset rfl hm)), hregC11 r (fun hm => hr (reg_mem_of_subset rfl hm)), hregC5 r (fun hm => hr (reg_mem_of_subset rfl hm))],
              fun a => (SymState.memEq_of_nil boMemNilMetaGL1 s1c _ a).trans ((hmemGL a).trans ((hmemC11 a).trans (hmemC5 a)))⟩
  obtain ⟨stM, s2, hstM_le, hstM, hs2_pc, hs2_21, hs2_22, hs2_5, hs2_6, hregM, hmemM⟩ := hMeta
  -- `[45..46]` `bo_meta_done` part 1 (`sd 104(sp), 112(sp)`) + `[47..56]` part 2 (`ld ADDR_EDGES`, `sd 120(sp), 128(sp)`, `s7=0`)
  have hs2_sp : s2.getReg .x2 = BO_SP_FRAME := by rw [hregM .x2 (by decide), hs1_sp]
  have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 ri.val := by rw [hregM .x8 (by decide), hs1_8]
  have hedgeAddr : (BitVec.ofNat 64 ri.val <<< 3) + 0x1110#64 = ADDR_EDGES + BitVec.ofNat 64 (8 * ri.val) := by
    fin_cases ri <;> decide
  have hstMD1 := symRun_reloc boSymMD1 boIndepMD1 (boSub 45 2 boBlkMD1 rfl (by decide)) s2 hs2_pc
    (by simp only [Result.obligs, boSymMD1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_sp]; decide)
  set s2a := boSymMD1.res.st.toState s2 (boSymMD1.res.pc.eval s2 + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 45)) - 0x1000#64)) with hs2a
  have hs2a_pc : s2a.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 47) := by rw [hs2a, SymState.toState_pc]; simp only [boSymMD1.res, E.eval]; decide
  have hregMD1 : ∀ r, s2a.getReg r = s2.getReg r := fun r => by rw [hs2a, SymState.toState_getReg]; cases r <;> rfl
  have hmemMD1 : MemEqOutside [(BO_SP_FRAME.toNat + 104, BO_SP_FRAME.toNat + 120)] s2 s2a := by
    rw [hs2a]; apply SymState.memEqOutside s2 _
    intro kv hkv a ha; have h0 := ha (BO_SP_FRAME.toNat + 104, BO_SP_FRAME.toNat + 120) (by simp)
    simp only [boSymMD1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, hs2_sp] at heq
       have := congrArg BitVec.toNat heq; simp only [BO_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega)
  have hs2a_sp : s2a.getReg .x2 = BO_SP_FRAME := (hregMD1 .x2).trans hs2_sp
  have hs2a_8 : s2a.getReg .x8 = BitVec.ofNat 64 ri.val := (hregMD1 .x8).trans hs2_8
  have hs2a_21 : s2a.getReg .x21 = BitVec.ofNat 64 (rowDepth ri.val) := (hregMD1 .x21).trans hs2_21
  have hstMD2 := symRun_reloc boSymMD2 boIndepMD2 (boSub 47 10 boBlkMD2 rfl (by decide)) s2a hs2a_pc
    (by simp only [Result.obligs, boSymMD2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hs2a_sp, hs2a_8, show (3#64 : Word).toNat % 64 = 3 from rfl, hedgeAddr, BitVec.add_zero, and_true, true_and]
        refine ⟨by decide, by decide, ?_⟩; fin_cases ri <;> decide)
  set s3 := boSymMD2.res.st.toState s2a (boSymMD2.res.pc.eval s2a + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 47)) - 0x1000#64)) with hs3
  have hs3_pc : s3.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 57) := by rw [hs3, SymState.toState_pc]; simp only [boSymMD2.res, E.eval]; decide
  have hregMD : RegsPreserved [.x7, .x23, .x28] s2 s3 := fun r hr =>
    (SymState.regsPreserved (by decide) s2a _ r hr).trans (hregMD1 r)
  have hmemMD2 : MemEqOutside [(BO_SP_FRAME.toNat + 120, BO_SP_FRAME.toNat + 136)] s2a s3 := by
    rw [hs3]; apply SymState.memEqOutside s2a _
    intro kv hkv a ha; have h0 := ha (BO_SP_FRAME.toNat + 120, BO_SP_FRAME.toNat + 136) (by simp)
    simp only [boSymMD2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, hs2a_sp] at heq
       have := congrArg BitVec.toNat heq; simp only [BO_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega)
  have hmemMD : MemEqOutside [(BO_SP_FRAME.toNat + 104, BO_SP_FRAME.toNat + 136)] s2 s3 := fun a ha => by
    have h0 := ha (BO_SP_FRAME.toNat + 104, BO_SP_FRAME.toNat + 136) (by simp)
    rw [hmemMD2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [] at h0 ⊢; omega),
      hmemMD1 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [] at h0 ⊢; omega)]
  have hstMD := hstMD1.trans hstMD2
  have hmem03 : MemEqOutside [(BO_SP_FRAME.toNat, BO_SP_FRAME.toNat + 136)] s s3 := fun a ha => by
    have h0 := ha (BO_SP_FRAME.toNat, BO_SP_FRAME.toNat + 136) (by simp)
    rw [hmemMD a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [] at h0 ⊢; omega), hmemM a,
      hmemProl01 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [] at h0 ⊢; omega)]
  have hs2a_edge : s2a.getMem (ADDR_EDGES + BitVec.ofNat 64 (8 * ri.val)) = BitVec.ofNat 64 (bgsRoundLf d ri) := by
    rw [hmemMD1 _ (fun rng hrng => by simp at hrng; subst hrng; left; fin_cases ri <;> decide),
      hmemM, hmemProl01 _ (fun rng hrng => by simp at hrng; subst hrng; left; fin_cases ri <;> decide)]
    exact decodedInMem_edge s d hdec ri
  have h1shD : (1#64 : Word) <<< ((BitVec.ofNat 64 (rowDepth ri.val)).toNat % 64) = BitVec.ofNat 64 (2 ^ rowDepth ri.val) := by
    fin_cases ri <;> decide
  have hinv3 : BoLoopInv s3 skSeed d ri ow nextBuf nextRow tap := by
    refine ⟨by rw [hregMD .x2 (by decide), hs2_sp],
      by rw [hregMD .x8 (by decide), hs2_8],
      by rw [hregMD .x9 (by decide), hregM .x9 (by decide), hs1_9],
      by rw [hregMD .x18 (by decide), hregM .x18 (by decide), hs1_18],
      by rw [hregMD .x19 (by decide), hregM .x19 (by decide), hs1_19],
      by rw [hregMD .x20 (by decide), hregM .x20 (by decide), hs1_20],
      by rw [hregMD .x21 (by decide), hs2_21],
      by rw [hregMD .x22 (by decide), hs2_22],
      by rw [hmemMD2 _ (fun rng hrng => by simp at hrng; subst hrng; left; decide), hs2a, SymState.toState_getMem]
         simp [boSymMD1.res, memEval, Addr.eval, E.eval, hs2_sp, hs2_5],
      by rw [hmemMD2 _ (fun rng hrng => by simp at hrng; subst hrng; left; decide), hs2a, SymState.toState_getMem]
         simp [boSymMD1.res, memEval, Addr.eval, E.eval, hs2_sp, hs2_6],
      by rw [hs3, SymState.toState_getMem]; simp only [boSymMD2.res, memEval, Addr.eval, E.eval, BinOp.eval,
           hs2a_sp, hs2a_8, show (3#64 : Word).toNat % 64 = 3 from rfl, hedgeAddr, BitVec.add_zero, hs2a_edge]
         simp,
      by rw [hs3, SymState.toState_getMem]; simp only [boSymMD2.res, memEval, Addr.eval, E.eval, BinOp.eval,
           hs2a_sp, hs2a_21]; simp only [↓reduceIte]; exact h1shD,
      hsk.of_memEqOutside hmem03 (fun rng hrng => by simp at hrng; subst hrng; decide),
      hro.of_memEqOutside hmem03 (fun rng hrng => by simp at hrng; subst hrng; decide),
      hdec.of_memEqOutside hmem03 (fun rng hrng => by simp at hrng; subst hrng; decide),
      fun hne => (hrow hne).of_memEqOutside hmem03 (by rcases hbuf with rfl | rfl <;> decide)
        (fun rng hrng => by simp at hrng; subst hrng; rcases hbuf with rfl | rfl <;> (right; decide))⟩
  -- Run full owner subtree `(rowDepth ri.val, 0)`
  have hsub := bo_subtree_spec skSeed d ri ow how nextBuf hbuf nextRow tap (rowDepth ri.val) 0 le_rfl (by simp)
    s3 hs3_pc (by simp [hs3, boSymMD2.res, RegFile.get, E.eval]) hinv3
  have hactAll : (tap && decide (0 * 2 ^ rowDepth ri.val ≤ bgsRoundLf d ri ∧ bgsRoundLf d ri < (0 + 1) * 2 ^ rowDepth ri.val)) = tap := by
    simp [bgsRoundLf_lt_pow d ri]
  refine ((SimRun.steps_then ((hstProl.trans hstM).trans hstMD) hsub).then_steps_var (M := 21)
    (Q := fun t res c =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = res.root.1 ∧ t.getReg .x11 = res.root.2.1.zeroExtend 64 ∧ t.getReg .x12 = quint64 res.root.2.2 ∧
      (tap = true → rowHasGuard ri.val = true → NarrNodeC t (bgsEdgeBase ri - 1) res.guard) ∧
      (tap = true → ∀ j : Fin 4, j.val < rowDepth ri.val → NarrNodeC t (bgsEdgeBase ri + j.val) (res.edges j)) ∧
      RegsPreserved bgsBuildOwnerClob s t ∧
      MemEqOutside (bgsBuildOwnerMemRanges ri tap) s t ∧
      c.steps ≤ 25000 ∧ c.cycles ≤ 120000 ∧ c.blocks = bgsOwnerBlocks ri)
    (fun s4 res c1 hP1 _ => by
      obtain ⟨c1', ⟨hs4_pc, hs4_23, hs4_24, hs4_25, hs4_26, _, hgn4, hed4, hreg4, hmem4, hc1_st, hc1_cyc, hc1_blk⟩, _, hc1_eq⟩ := hP1
      rw [if_neg (lt_irrefl _)] at hs4_pc
      rw [hactAll] at hmem4
      have hs4_sp : s4.getReg .x2 = BO_SP_FRAME := by rw [hreg4 .x2 (by decide), hinv3.1]
      have hs4_m128 : s4.getMem (BO_SP_FRAME + 128#64) = BitVec.ofNat 64 (2 ^ rowDepth ri.val) := by
        rw [hmem4 _ (fun rng hrng => by
          have := (boSubWorkRanges_disj_inv ri tap (rowDepth ri.val) le_rfl nextBuf hbuf rng hrng).2.2.2.2
          have hto : (BO_SP_FRAME + 128#64).toNat = BO_SP_FRAME.toNat + 128 := by decide
          rw [hto]; rcases this with h | h <;> omega)]
        exact hinv3.2.2.2.2.2.2.2.2.2.2.2.1
      -- `[286..288]` exit leaf loop (`s7 + 1 = 2^depth`, branch not taken -> `[289]`)
      have hstLN := symRun_reloc boSymLfNext boIndepLfNext (boSub 286 3 boBlkLfNext rfl (by decide)) s4 hs4_pc
        (by simp only [Result.obligs, boSymLfNext.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs4_sp]; decide)
      set s5 := boSymLfNext.res.st.toState s4 (boSymLfNext.res.pc.eval s4 + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 286)) - 0x1000#64)) with hs5
      have haddExit : BitVec.ofNat 64 ((0 + 1) * 2 ^ rowDepth ri.val - 1) + 1#64 = BitVec.ofNat 64 (2 ^ rowDepth ri.val) := by
        fin_cases ri <;> decide
      have hs5_pc : s5.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 289) := by
        rw [hs5, SymState.toState_pc]
        simp only [boSymLfNext.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs4_sp, hs4_m128, hs4_23, haddExit,
          bv_ult_eq, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
      have hregLN : RegsPreserved [.x5, .x23] s4 s5 := SymState.regsPreserved (by decide) s4 _
      have hmemLN : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil boMemNilLfNext s4 _
      have hs5_sp : s5.getReg .x2 = BO_SP_FRAME := by rw [hregLN .x2 (by decide), hs4_sp]
      -- `[289..305]` Epilogue + `[306]` `ret`
      have hstEp := symRun_reloc boSymEp boIndepEp (boSub 289 17 boBlkEp rfl (by decide)) s5 hs5_pc
        (by simp only [Result.obligs, boSymEp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs5_sp, BitVec.add_zero]; decide)
      set s6 := boSymEp.res.st.toState s5 (boSymEp.res.pc.eval s5 + ((SG_BO_BASE + BitVec.ofNat 64 (4 * 289)) - 0x1000#64)) with hs6
      have hs6_pc : s6.pc = SG_BO_BASE + BitVec.ofNat 64 (4 * 306) := by rw [hs6, SymState.toState_pc]; simp only [boSymEp.res, E.eval]; decide
      have hregEp : RegsPreserved [.x1, .x2, .x8, .x9, .x10, .x11, .x12, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] s5 s6 :=
        SymState.regsPreserved (by decide) s5 _
      have hmemEp : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil boMemNilEp s5 _
      have hret := Steps.of_ret codeAt_SG_bgs_build_owner 306 rfl s6 hs6_pc
      set t := s6.setPC (s6.getReg .x1 &&& ~~~1#64) with ht
      have hsaved5 : ∀ off : Nat, off ≤ 96 →
          s5.getMem (BO_SP_FRAME + BitVec.ofNat 64 off) = s1.getMem (BO_SP_FRAME + BitVec.ofNat 64 off) := fun off hoff => by
        have hto : (BO_SP_FRAME + BitVec.ofNat 64 off).toNat = BO_SP_FRAME.toNat + off := by
          simp only [BO_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hD4 : rowDepth ri.val ≤ 4 := by unfold rowDepth; split <;> decide
        have h4 : ∀ rng ∈ boSubWorkRanges ri tap (rowDepth ri.val),
            (BO_SP_FRAME + BitVec.ofNat 64 off).toNat < rng.1 ∨ rng.2 ≤ (BO_SP_FRAME + BitVec.ofNat 64 off).toNat := by
          intro rng hrng; rw [hto]; unfold boSubWorkRanges at hrng; cases tap with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl
            · right; simp only [BO_SP_FRAME, BitVec.toNat_ofNat]; omega
            · right; simp only [ADDR_OSTACK, BO_SP_FRAME, BitVec.toNat_ofNat]; omega
            · left; omega
          | true =>
            have heb49 : bgsEdgeBase ri ≤ 49 := by fin_cases ri <;> decide
            have hebD49 : bgsEdgeBase ri + rowDepth ri.val ≤ 49 := by fin_cases ri <;> decide
            simp only [↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with (hg | he) | (rfl | rfl | rfl)
            · by_cases hrg : rowHasGuard ri.val = true
              · simp only [hrg, ↓reduceIte, List.mem_singleton] at hg; subst hg; right; simp only [ADDR_NARR, BO_SP_FRAME, BitVec.toNat_ofNat]; omega
              · simp only [if_neg hrg, List.not_mem_nil] at hg
            · by_cases hd0 : 0 < rowDepth ri.val
              · simp only [hd0, ↓reduceIte, List.mem_singleton] at he; subst he; right; simp only [ADDR_NARR, BO_SP_FRAME, BitVec.toNat_ofNat]; omega
              · simp only [if_neg hd0, List.not_mem_nil] at he
            · right; simp only [BO_SP_FRAME, BitVec.toNat_ofNat]; omega
            · right; simp only [ADDR_OSTACK, BO_SP_FRAME, BitVec.toNat_ofNat]; omega
            · left; omega
        rw [hmemLN, hmem4 _ h4, hmemMD _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; rw [hto]; left; omega), hmemM]
      have hs6_1 : s6.getReg .x1 = s.getReg .x1 := by
        rw [hs6, SymState.toState_getReg]; simp only [boSymEp.res, RegFile.get, E.eval, Addr.eval, hs5_sp, BitVec.add_zero]
        have h0 := hsaved5 0 (by decide); simp only [BitVec.add_zero] at h0; rw [h0]; exact hs1_saved 0 .x1 (Or.inl ⟨rfl, rfl⟩)
      have hmem4t : ∀ a, t.getMem a = s4.getMem a := fun a => by rw [ht, MachineState.getMem_setPC, hmemEp, hmemLN]
      refine ⟨21, 21, t, le_rfl, Steps.of_eq ((hstLN.trans hstEp).trans hret) (by simp [boSymLfNext.res, boSymEp.res]) (by simp [boSymLfNext.res, boSymEp.res]),
        by change s6.getReg .x1 &&& ~~~1#64 = _; rw [hs6_1],
        by rw [ht, MachineState.getReg_setPC, hs6, SymState.toState_getReg]; simp [boSymEp.res, RegFile.get, E.eval, hregLN .x24 (by decide), hs4_24],
        by rw [ht, MachineState.getReg_setPC, hs6, SymState.toState_getReg]; simp [boSymEp.res, RegFile.get, E.eval, hregLN .x25 (by decide), hs4_25],
        by rw [ht, MachineState.getReg_setPC, hs6, SymState.toState_getReg]; simp [boSymEp.res, RegFile.get, E.eval, hregLN .x26 (by decide), hs4_26],
        fun htT hrg => by
          have hn := hgn4 htT hrg (by simp : 0 * 2 ^ rowDepth ri.val ≤ bgsRoundLf d ri) (by simpa using bgsRoundLf_lt_pow d ri)
          exact ⟨(hmem4t _).trans hn.1, (hmem4t _).trans hn.2.1, (hmem4t _).trans hn.2.2⟩,
        fun htT j hj => by
          have hn := hed4 htT (by simp : 0 * 2 ^ rowDepth ri.val ≤ bgsRoundLf d ri) (by simpa using bgsRoundLf_lt_pow d ri) j (by omega) hj
          exact ⟨(hmem4t _).trans hn.1, (hmem4t _).trans hn.2.1, (hmem4t _).trans hn.2.2⟩,
        ?_, ?_,
        by rw [hc1_eq]; simp only [ExecCost.add, boSymProl1.res, boSymProl2.res, boSymMD1.res, boSymMD2.res] at hc1_st ⊢
           have : boSubSteps (rowDepth ri.val) ≤ 24500 := by unfold rowDepth; split <;> decide
           omega,
        by rw [hc1_eq]; simp only [ExecCost.add, boSymProl1.res, boSymProl2.res, boSymMD1.res, boSymMD2.res] at hc1_cyc ⊢
           have : boSubCycles (rowDepth ri.val) ≤ 115000 := by unfold rowDepth; split <;> decide
           omega,
        by rw [hc1_eq]; simp only [ExecCost.add, hc1_blk, bgsOwnerBlocks]; omega⟩
      · -- `RegsPreserved bgsBuildOwnerClob s t`
        intro reg hreg
        rw [ht, MachineState.getReg_setPC]
        by_cases h1 : reg = .x1; · subst h1; exact hs6_1
        by_cases h2 : reg = .x2; · subst h2; rw [hs6, SymState.toState_getReg]; simp [boSymEp.res, RegFile.get, E.eval, BinOp.eval, hs5_sp, BO_SP_FRAME, BS_SP_FRAME, hsp]
        by_cases h8 : reg = .x8; · subst h8; rw [hs6, SymState.toState_getReg]; simp only [boSymEp.res, RegFile.get, E.eval, Addr.eval, hs5_sp]; exact (hsaved5 8 (by decide)).trans (hs1_saved 8 .x8 (by simp))
        by_cases h9 : reg = .x9; · subst h9; rw [hs6, SymState.toState_getReg]; simp only [boSymEp.res, RegFile.get, E.eval, Addr.eval, hs5_sp]; exact (hsaved5 16 (by decide)).trans (hs1_saved 16 .x9 (by simp))
        by_cases h18 : reg = .x18; · subst h18; rw [hs6, SymState.toState_getReg]; simp only [boSymEp.res, RegFile.get, E.eval, Addr.eval, hs5_sp]; exact (hsaved5 24 (by decide)).trans (hs1_saved 24 .x18 (by simp))
        by_cases h19 : reg = .x19; · subst h19; rw [hs6, SymState.toState_getReg]; simp only [boSymEp.res, RegFile.get, E.eval, Addr.eval, hs5_sp]; exact (hsaved5 32 (by decide)).trans (hs1_saved 32 .x19 (by simp))
        by_cases h20 : reg = .x20; · subst h20; rw [hs6, SymState.toState_getReg]; simp only [boSymEp.res, RegFile.get, E.eval, Addr.eval, hs5_sp]; exact (hsaved5 40 (by decide)).trans (hs1_saved 40 .x20 (by simp))
        by_cases h21 : reg = .x21; · subst h21; rw [hs6, SymState.toState_getReg]; simp only [boSymEp.res, RegFile.get, E.eval, Addr.eval, hs5_sp]; exact (hsaved5 48 (by decide)).trans (hs1_saved 48 .x21 (by simp))
        by_cases h22 : reg = .x22; · subst h22; rw [hs6, SymState.toState_getReg]; simp only [boSymEp.res, RegFile.get, E.eval, Addr.eval, hs5_sp]; exact (hsaved5 56 (by decide)).trans (hs1_saved 56 .x22 (by simp))
        by_cases h23 : reg = .x23; · subst h23; rw [hs6, SymState.toState_getReg]; simp only [boSymEp.res, RegFile.get, E.eval, Addr.eval, hs5_sp]; exact (hsaved5 64 (by decide)).trans (hs1_saved 64 .x23 (by simp))
        by_cases h24 : reg = .x24; · subst h24; rw [hs6, SymState.toState_getReg]; simp only [boSymEp.res, RegFile.get, E.eval, Addr.eval, hs5_sp]; exact (hsaved5 72 (by decide)).trans (hs1_saved 72 .x24 (by simp))
        by_cases h25 : reg = .x25; · subst h25; rw [hs6, SymState.toState_getReg]; simp only [boSymEp.res, RegFile.get, E.eval, Addr.eval, hs5_sp]; exact (hsaved5 80 (by decide)).trans (hs1_saved 80 .x25 (by simp))
        by_cases h26 : reg = .x26; · subst h26; rw [hs6, SymState.toState_getReg]; simp only [boSymEp.res, RegFile.get, E.eval, Addr.eval, hs5_sp]; exact (hsaved5 88 (by decide)).trans (hs1_saved 88 .x26 (by simp))
        by_cases h27 : reg = .x27; · subst h27; rw [hs6, SymState.toState_getReg]; simp only [boSymEp.res, RegFile.get, E.eval, Addr.eval, hs5_sp]; exact (hsaved5 96 (by decide)).trans (hs1_saved 96 .x27 (by simp))
        have hreg' : reg ∉ [.x1, .x2, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31] := by
          intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact h1 rfl | exact h2 rfl | exact h8 rfl | exact h9 rfl | exact h18 rfl | exact h19 rfl | exact h20 rfl | exact h21 rfl | exact h22 rfl | exact h23 rfl | exact h24 rfl | exact h25 rfl | exact h26 rfl | exact h27 rfl | exact hreg (by decide)
        rw [hregEp reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
          hregLN reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
          hreg4 reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
          hregMD reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
          hregM reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
          hregProl reg (fun hm => hreg' (reg_mem_of_subset rfl hm))]
      · -- `MemEqOutside (bgsBuildOwnerMemRanges ri tap) s t`
        intro a ha
        have hH := ha (0x1000, 0x1060) (by unfold bgsBuildOwnerMemRanges; cases tap <;> simp)
        have hO := ha (ADDR_OSTACK.toNat, ADDR_OSTACK.toNat + 128) (by unfold bgsBuildOwnerMemRanges; cases tap <;> simp)
        have hSP := ha (BO_SP_FRAME.toNat, BS_SP_FRAME.toNat) (by unfold bgsBuildOwnerMemRanges; cases tap <;> simp)
        rw [hmem4t a, hmem4 a (fun rng hrng => by
          have hD4 : rowDepth ri.val ≤ 4 := by unfold rowDepth; split <;> decide
          unfold boSubWorkRanges at hrng; cases tap with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl
            · exact hH
            · simp only [ADDR_OSTACK, BitVec.toNat_ofNat] at hO ⊢; omega
            · simp only [BO_SP_FRAME, BS_SP_FRAME, BitVec.toNat_ofNat] at hSP ⊢; omega
          | true =>
            have hN := ha (ADDR_NARR.toNat + 32 * (if rowHasGuard ri.val then bgsEdgeBase ri - 1 else bgsEdgeBase ri),
                ADDR_NARR.toNat + 32 * (bgsEdgeBase ri + rowDepth ri.val))
              (by unfold bgsBuildOwnerMemRanges; simp)
            simp only [↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with (hg | he) | (rfl | rfl | rfl)
            · by_cases hrg : rowHasGuard ri.val = true
              · simp only [hrg, ↓reduceIte, List.mem_singleton] at hg; subst hg; simp only [hrg, ↓reduceIte] at hN; omega
              · simp only [if_neg hrg, List.not_mem_nil] at hg
            · by_cases hd0 : 0 < rowDepth ri.val
              · simp only [hd0, ↓reduceIte, List.mem_singleton] at he; subst he
                cases hrg : rowHasGuard ri.val <;> simp only [hrg, Bool.false_eq_true, ↓reduceIte] at hN <;> omega
              · simp only [if_neg hd0, List.not_mem_nil] at he
            · exact hH
            · simp only [ADDR_OSTACK, BitVec.toNat_ofNat] at hO ⊢; omega
            · simp only [BO_SP_FRAME, BS_SP_FRAME, BitVec.toNat_ofNat] at hSP ⊢; omega),
          hmem03 a (fun rng hrng => by simp at hrng; subst hrng; simp [BO_SP_FRAME, BS_SP_FRAME] at hSP ⊢; omega)])).conseq
    (by
      have hsubB : boSubSteps (rowDepth ri.val) ≤ 24500 := by unfold rowDepth; split <;> decide
      simp only [boSymProl1.res, boSymProl2.res, boSymMD1.res, boSymMD2.res]; omega)
    (fun _ _ _ h _ => h)

end ShrincsGolfCandidate.F5_2871.Machine.BgsBuildOwnerProof
