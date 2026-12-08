import ShrincsGolf
import ShrincsGolfCandidate.F5_2871.Requests
import ShrincsGolfCandidate.F5_2871.Digits
import ShrincsGolfCandidate.F5_2871.DigitsCarry
import ShrincsGolfCandidate.F5_2871.BgsCode
import ShrincsGolfCandidate.F5_2871.GateCarry
import ShrincsGolfCandidate.F5_2871.Top39

/-!
# F5_2871 Functional Specification (`S = 2,851 B`, Pure-Additive Fermat-5 `ALL11_1G_L3` + Dense Carry + Folded Salt + Gate Carry)

Derived from submission 5e052658's file of the same name (Apache 2.0). Changed for the dense layer labels: the
signature is 2,851 bytes (`SIG_BYTES`); the four carried `auth[l][0]` slots omit 15 low bits each, so their middle
fields are 9 bits and the middle region carries 472 of 475 middle bits (`MID_BYTES = 59`), the other 3 going to the
tail's top field (`TOP_BITS = 204`); the carried widths are `htP = [15, 15, 15, 15]` and the layer digest is read by
the ranking decoder of `DigitsCarry`; with the layer-1 target sum 508 (`Digits`), layer 1 verifies one chain step
fewer: `VERIFY_COMPS = 2,338` and layer 1's call count 428 in `verifyCallsF`. The ideal signer and verifier, the
gate carry, the radix-155 tail, `WireCodec` and every other statement keep their original shapes.

Pure deterministic specification of the scheme with the dense digest decoder:
- 129-bit folded salt-walk (`PR #301`, zero transmitted FTS counter, 1 `H_MSG` call in verify),
- 12-round Guardless/1-Guard Sparse De Bruijn BGS-CC (`ALL11_1G_L3`, `u = 64`, `T = 2^37`),
- 4-layer pure power-of-2 XMSS with a one-pass WOTS+C digest carry on dense layer labels (`P = [15, 15, 15, 15]`),
- gate carry: the 16 `H_MSG` answer bits `48..63`, forced to zero by the gate `w0 >>> 37 < 1390`, must
  equal the low 16 bits of the top-tree authentication node `auth[3][7]` (`gcTgtF`); the verifier
  reads them from the answer (`hmsgC16`) and splices them back (`gcSpliceTop`), so the signature omits
  them,
- 8B-header 6-block `WOTS_COMPRESS` (`l ≤ 23`),
- exact compression bounds (`KEYGEN_CALLS = 355,071`, `VERIFY_COMPS = 2,338`, `SIGN_DET_COMPS = 3,462,630`),
- and deterministic correctness (`verify_sign_eq_true`).
-/

namespace ShrincsGolfCandidate.F5_2871.Spec

open ShrincsGolf BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.OccOwner
open ShrincsGolfCandidate.F5_2871.Top39

set_option exponentiation.threshold 1000

abbrev SIG_BYTES : Nat := 2851
abbrev N_CHAIN : Nat := 135
abbrev N_MERKLE : Nat := 42
abbrev N_NODES : Nat := 177

abbrev CHAIN_LO_BYTES : Nat := 2025   -- 135 * 15
abbrev MERKLE_LO_BYTES : Nat := 578   -- 37 * 14 + 5 * 12
abbrev MID_BYTES : Nat := 59          -- 472 of the 475 mid bits (135 * 1 + 37 * 8 + 9 + 9 + 9 + 9 + 8)
abbrev TAIL_BYTES : Nat := 189        -- 1,512 bits
abbrev FTS_CTR_BITS : Nat := 25
abbrev FTS_MAX_CTR : Nat := 2 ^ 25 - 1
abbrev TOP_BITS : Nat := 204          -- 129 (salt) + 4 * 18 (counter low bits) + 3 (top mid bits)
/-- Mixed radix of the four counter high digits: `22 * 22 * 17 * 13` (`ctr0 / 2^18 < 22`, `ctr1 / 2^18 < 22`,
`ctr2 / 2^18 < 17`, `ctr3 / 2^18 < 13`). -/
abbrev CTR_HI_RADIX : Nat := 106964

/-- Exclusive bound of the canonical tail integer `Σ sym_i 155^i + 155^177 * (ctrHi + 106964 * topBits)`. -/
abbrev TAIL_LIMIT : Nat := 155 ^ N_NODES * CTR_HI_RADIX * 2 ^ TOP_BITS

theorem wire_bytes_sum :
    CHAIN_LO_BYTES + MERKLE_LO_BYTES + MID_BYTES + TAIL_BYTES = SIG_BYTES := by decide

theorem tail_limit_lt : TAIL_LIMIT < 2 ^ (8 * TAIL_BYTES) := by
  unfold TAIL_LIMIT N_NODES CTR_HI_RADIX TOP_BITS TAIL_BYTES
  decide +kernel

/-! ### Key / Node 16-Byte Helpers and Hypertree Addressing -/

def skSeedOf (sk : SecretKey) : Node :=
  (sk.extractLsb' 0 64, sk.extractLsb' 64 64)

def skPrfOf (sk : SecretKey) : Node :=
  (sk.extractLsb' 128 64, sk.extractLsb' 192 64)

def packNode16 (n : Node) : PublicKey := n.2 ++ n.1

def unpackNode16 (pk : PublicKey) : Node :=
  (pk.extractLsb' 0 64, pk.extractLsb' 64 64)

theorem unpackNode16_packNode16 (n : Node) : unpackNode16 (packNode16 n) = n := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [unpackNode16, packNode16, BitVec.getLsbD_extractLsb', hi, decide_true,
      Bool.true_and, Nat.zero_add, BitVec.getLsbD_append, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [unpackNode16, packNode16, BitVec.getLsbD_extractLsb', hi, decide_true,
      Bool.true_and, BitVec.getLsbD_append, show ¬ (64 + i < 64) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]

theorem packNode16_injective : Function.Injective packNode16 := by
  intro a b h
  have := congrArg unpackNode16 h
  simpa only [unpackNode16_packNode16] using this

def htShift : Fin 4 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => 20
  | ⟨3, _⟩ => 29

def htLeafIdx (pos : Nat) (layer : Fin 4) : Nat :=
  (pos / 2 ^ htShift layer) % 2 ^ htH layer

def htTreeAddr (pos : Nat) (layer : Fin 4) : BitVec 64 :=
  BitVec.ofNat 64 (pos / 2 ^ (htShift layer + htH layer))

theorem htTreeAddr_toNat_lt (pos : Nat) (hpos : pos < BGS_POS) (layer : Fin 4) :
    (htTreeAddr pos layer).toNat < 2 ^ 40 := by
  unfold htTreeAddr
  rw [BitVec.toNat_ofNat]
  have hlt : pos / 2 ^ (htShift layer + htH layer) < 2 ^ 40 := by
    have : pos < 2 ^ 37 := hpos
    calc pos / 2 ^ (htShift layer + htH layer) ≤ pos := Nat.div_le_self ..
      _ < 2 ^ 40 := lt_trans this (by decide)
  rw [Nat.mod_eq_of_lt (lt_trans hlt (by decide))]
  exact hlt

theorem htTreeAddr_top_zero (pos : Nat) (hpos : pos < BGS_POS) :
    htTreeAddr pos ⟨3, by decide⟩ = 0#64 := by
  unfold htTreeAddr htShift htH
  have hdiv : pos / 2 ^ (29 + 8) = 0 := Nat.div_eq_of_lt hpos
  rw [hdiv]

/-! ### Exact Signature Structures -/

/-- Guarded depth-4 BGS-CC round signature (`ri = 5`): leaf guard + 4 edge siblings. -/
structure BgsRoundG4Sig where
  guard : NodeC
  edges : Fin 4 → NodeC
  deriving DecidableEq

/-- Guarded depth-3 terminal BGS-CC round signature (`ri = 11`): leaf guard + 3 edge siblings. -/
structure BgsRoundG3Sig where
  guard : NodeC
  edges : Fin 3 → NodeC
  deriving DecidableEq

/-- One hypertree layer signature (`l ∈ Fin 4`): `htL l` `NodeC` chains + `htH l` `NodeM` siblings + full counter. -/
structure HtLayerSig (l : Fin 4) where
  wots : Fin (htL l) → NodeC
  auth : Fin (htH l) → NodeM
  ctr  : BitVec (htCtrBits l)
  deriving DecidableEq

/-- Structured representation of a 2,871-byte `F5_2871` signature. -/
structure Sig where
  salt      : Salt
  uPath0    : NodeC
  uPath     : Fin 5 → NodeM
  bgs0      : Fin 4 → NodeC           -- ri = 0 (guardless)
  bgsHi     : Fin 4 → Fin 4 → NodeC   -- ri = 1..4 (guardless)
  bgs5      : BgsRoundG4Sig           -- ri = 5 (guarded firewall)
  bgsLo     : Fin 5 → Fin 4 → NodeC   -- ri = 6..10 (guardless)
  bgsL      : BgsRoundG3Sig           -- ri = 11 (guarded terminal L=3)
  ht        : (l : Fin 4) → HtLayerSig l
  validTail : Bool := true
  deriving DecidableEq

/-- Level-0 authentication index `⟨0, htH_pos l⟩`. -/
def authZero (l : Fin 4) : Fin (htH l) := ⟨0, htH_pos l⟩

/-- Canonical cleared-carry invariant on a structured signature (`auth[l][0].lo % 2^P[l] = 0`). -/
def CarryCleared (s : Sig) : Prop :=
  ∀ l : Fin 4, carryTarget l ((s.ht l).auth (authZero l)) = 0

instance (s : Sig) : Decidable (CarryCleared s) := by
  unfold CarryCleared; infer_instance

/-- Canonical per-layer counter bound (`ctr < htCtrCap l`: `22 * 2^18`, `22 * 2^18`, `17 * 2^18`, `13 * 2^18`). -/
def CtrInBounds (s : Sig) : Prop :=
  ∀ l : Fin 4, (s.ht l).ctr.toNat < htCtrCap l

instance (s : Sig) : Decidable (CtrInBounds s) := by
  unfold CtrInBounds; infer_instance

/-- Splice carried payload `t` into `auth[l][0]` of a layer signature. -/
def splicedAuth (l : Fin 4) (s : HtLayerSig l) (t : Nat) : Fin (htH l) → NodeM :=
  fun k => if k.val = 0 then carrySplice l (s.auth k) t else s.auth k

/-! ### Gate Carry on `auth[3][7]` (Merkle Slot 41) -/

/-- The gate-carried authentication node: level `7` of the top layer (`auth[3][7]`). -/
def gcIdx : Fin (htH ⟨3, by decide⟩) := ⟨7, by decide⟩

/-- Low 16 bits of a `NodeM` (the gate-carried part of `auth[3][7]`). -/
def gcTarget (n : NodeM) : Nat :=
  n.1.toNat % 2 ^ GC_BITS

theorem gcTarget_lt (n : NodeM) : gcTarget n < 2 ^ GC_BITS :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

/-- Clear the low 16 bits of a `NodeM` for the wire. -/
def gcClear (n : NodeM) : NodeM :=
  (n.1 &&& ~~~(BitVec.ofNat 64 (2 ^ GC_BITS - 1)), n.2.1, n.2.2)

/-- Put a 16-bit value `t` back into a cleared `NodeM`. -/
def gcSplice (n : NodeM) (t : Nat) : NodeM :=
  (n.1 ||| BitVec.ofNat 64 (t % 2 ^ GC_BITS), n.2.1, n.2.2)

theorem gcTarget_gcClear (n : NodeM) : gcTarget (gcClear n) = 0 := by
  unfold gcTarget gcClear
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
  by_cases hi : i < GC_BITS
  · have hi64 : i < 64 := by unfold GC_BITS at hi; omega
    simp only [hi, decide_true, Bool.true_and]
    rw [BitVec.testBit_toNat, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
    simp [hi64, Nat.testBit_two_pow_sub_one, hi]
  · simp [hi]

theorem gcSplice_gcClear (n : NodeM) : gcSplice (gcClear n) (gcTarget n) = n := by
  rcases n with ⟨lo, hi, q⟩
  refine Prod.ext ?_ rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  simp only [gcSplice, gcClear, gcTarget, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hi64, decide_true, Bool.true_and,
    Nat.testBit_two_pow_sub_one, Nat.mod_mod]
  by_cases hiP : i < GC_BITS
  · simp only [hiP, decide_true, Bool.not_true, Bool.and_false, Bool.false_or,
      Nat.testBit_mod_two_pow, Bool.true_and]
    rfl
  · simp only [hiP, decide_false, Bool.not_false, Bool.and_true,
      Nat.testBit_mod_two_pow, Bool.false_and, Bool.or_false]

theorem gcClear_gcSplice (n : NodeM) (t : Nat) : gcClear (gcSplice n t) = gcClear n := by
  rcases n with ⟨lo, hi, q⟩
  refine Prod.ext ?_ rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  simp only [gcClear, gcSplice, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
    BitVec.getLsbD_ofNat, hi64, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
  by_cases hiP : i < GC_BITS
  · simp [hiP]
  · simp [hiP, Nat.testBit_mod_two_pow]

theorem gcTarget_gcSplice (n : NodeM) (t : Nat) (hclear : gcTarget n = 0) (ht : t < 2 ^ GC_BITS) :
    gcTarget (gcSplice n t) = t := by
  unfold gcTarget gcSplice
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hiP : i < GC_BITS
  · simp only [hiP, decide_true, Bool.true_and]
    have hi64 : i < 64 := by unfold GC_BITS at hiP; omega
    change (n.1 ||| BitVec.ofNat 64 (t % 2 ^ GC_BITS)).getLsbD i = t.testBit i
    rw [BitVec.getLsbD_or, BitVec.getLsbD_ofNat]
    simp only [hi64, decide_true, Bool.true_and, Nat.mod_eq_of_lt ht]
    have h0 : n.1.getLsbD i = false := by
      have := Nat.testBit_mod_two_pow n.1.toNat GC_BITS i
      rw [show n.1.toNat % 2 ^ GC_BITS = 0 from hclear, Nat.zero_testBit,
        decide_eq_true hiP, Bool.true_and] at this
      exact this.symm
    rw [h0, Bool.false_or]
  · simp only [hiP, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- Clear the gate-carried bits of `auth[3][7]` in a top-layer signature. -/
def gcClearTop (ls : HtLayerSig ⟨3, by decide⟩) : HtLayerSig ⟨3, by decide⟩ :=
  { ls with auth := fun k => if k.val = 7 then gcClear (ls.auth k) else ls.auth k }

/-- Splice 16 gate-carried bits into `auth[3][7]` of a top-layer signature. -/
def gcSpliceTop (ls : HtLayerSig ⟨3, by decide⟩) (t : Nat) : HtLayerSig ⟨3, by decide⟩ :=
  { ls with auth := fun k => if k.val = 7 then gcSplice (ls.auth k) t else ls.auth k }

/-- Canonical cleared gate-carry invariant (`auth[3][7].lo % 2^16 = 0`). -/
def GcCleared (s : Sig) : Prop :=
  gcTarget ((s.ht ⟨3, by decide⟩).auth gcIdx) = 0

instance (s : Sig) : Decidable (GcCleared s) := by
  unfold GcCleared; infer_instance

theorem gcSplice_zero (m : NodeM) : gcSplice m 0 = m := by
  rcases m with ⟨a, b, c⟩
  simp [gcSplice]

theorem gcClear_of_cleared (n : NodeM) (hcl : gcTarget n = 0) : gcClear n = n := by
  have h := gcSplice_gcClear n
  rw [hcl, gcSplice_zero] at h
  exact h

theorem gcClearTop_gcSpliceTop (ls : HtLayerSig ⟨3, by decide⟩) (t : Nat)
    (hcl : gcTarget (ls.auth gcIdx) = 0) : gcClearTop (gcSpliceTop ls t) = ls := by
  rcases ls with ⟨w, a, c⟩
  unfold gcSpliceTop gcClearTop
  dsimp only
  congr 1
  funext k
  by_cases hk : k.val = 7
  · have hke : k = gcIdx := Fin.ext hk
    rw [if_pos hk, if_pos hk, hke, gcClear_gcSplice]
    exact gcClear_of_cleared _ hcl
  · rw [if_neg hk, if_neg hk]

/-- The signature the gate-carry verifier actually checks: `auth[3][7]` with `c` spliced back. -/
def gcSpliceSig (s : Sig) (c : Nat) : Sig :=
  { s with ht := fun l => match l with
    | ⟨0, h⟩ => s.ht ⟨0, h⟩
    | ⟨1, h⟩ => s.ht ⟨1, h⟩
    | ⟨2, h⟩ => s.ht ⟨2, h⟩
    | ⟨3, _⟩ => gcSpliceTop (s.ht ⟨3, by decide⟩) c }

theorem gcSpliceSig_ht3 (s : Sig) (c : Nat) :
    (gcSpliceSig s c).ht ⟨3, by decide⟩ = gcSpliceTop (s.ht ⟨3, by decide⟩) c := rfl

theorem gcSpliceSig_ht_lt (s : Sig) (c : Nat) (l : Fin 4) (hl : l.val < 3) :
    (gcSpliceSig s c).ht l = s.ht l := by
  fin_cases l
  · rfl
  · rfl
  · rfl
  · exact absurd hl (by decide)

theorem gcSpliceTop_gcClearTop (ls : HtLayerSig ⟨3, by decide⟩) :
    gcSpliceTop (gcClearTop ls) (gcTarget (ls.auth gcIdx)) = ls := by
  rcases ls with ⟨w, a, c⟩
  unfold gcSpliceTop gcClearTop
  dsimp only
  congr 1
  funext k
  by_cases hk : k.val = 7
  · have hke : k = gcIdx := Fin.ext hk
    rw [if_pos hk, if_pos hk, hke]
    exact gcSplice_gcClear _
  · rw [if_neg hk, if_neg hk]

/-- Every one of the 177 transmitted nodes has a radix-155 top symbol (`Top39.ValidC` / `Top39.ValidM`);
the wire sends that symbol as one base-155 digit. -/
def NodesValid (s : Sig) : Prop :=
  ValidC s.uPath0 ∧ (∀ k, ValidM (s.uPath k)) ∧ (∀ d, ValidC (s.bgs0 d)) ∧
  (∀ r d, ValidC (s.bgsHi r d)) ∧ ValidC s.bgs5.guard ∧ (∀ d, ValidC (s.bgs5.edges d)) ∧
  (∀ r d, ValidC (s.bgsLo r d)) ∧ ValidC s.bgsL.guard ∧ (∀ d, ValidC (s.bgsL.edges d)) ∧
  ∀ l, (∀ c, ValidC ((s.ht l).wots c)) ∧ ∀ k, ValidM ((s.ht l).auth k)

/-! ### Wire Codec Interface (instantiated by `F5_2871.Wire`) -/

class WireCodec where
  encodeSig : Sig → Bytes SIG_BYTES
  decodeSig : Bytes SIG_BYTES → Sig
  decode_cleared : ∀ raw, CarryCleared (decodeSig raw)
  decode_ctr : ∀ raw, CtrInBounds (decodeSig raw)
  decode_gc : ∀ raw, GcCleared (decodeSig raw)
  decode_valid : ∀ raw, NodesValid (decodeSig raw)
  decode_encode : ∀ s, s.validTail = true → CarryCleared s → CtrInBounds s → GcCleared s →
    NodesValid s → decodeSig (encodeSig s) = s
  encode_decode : ∀ raw, (decodeSig raw).validTail = true → encodeSig (decodeSig raw) = raw

/-! ### Deterministic Hash Chains & Counter Search -/

def findCtrAux (pred : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, start => if pred start then some start else findCtrAux pred n (start + 1)

theorem findCtrAux_spec (pred : Nat → Bool) (n start c : Nat)
    (h : findCtrAux pred n start = some c) :
    start ≤ c ∧ c < start + n ∧ pred c = true ∧ ∀ k, start ≤ k → k < c → pred k = false := by
  induction n generalizing start with
  | zero => simp [findCtrAux] at h
  | succ n ih =>
    unfold findCtrAux at h
    split at h
    · rename_i hp
      injection h with hc; subst hc
      exact ⟨le_rfl, by omega, hp, fun _ h1 h2 => by omega⟩
    · rename_i hp
      have hpf : pred start = false := Bool.eq_false_iff.mpr hp
      obtain ⟨h1, h2, h3, h4⟩ := ih (start + 1) h
      refine ⟨by omega, by omega, h3, fun k hk1 hk2 => ?_⟩
      by_cases hks : k = start
      · subst hks; exact hpf
      · exact h4 k (by omega) hk2

/-- Count how many oracle trials `findCtrAux` inspects before stopping (bounded by `n`). -/
def findCtrSteps (pred : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, start => if pred start then 1 else 1 + findCtrSteps pred n (start + 1)

theorem findCtrSteps_le (pred : Nat → Bool) (n start : Nat) :
    findCtrSteps pred n start ≤ n := by
  induction n generalizing start with
  | zero => exact le_rfl
  | succ n ih =>
    unfold findCtrSteps
    split
    · omega
    · have := ih (start + 1); omega

def bgsGuardChainF (h : Hash) (ri ow lf : Nat) (tIdx : BitVec 64) :
    Nat → NodeC → Nat → NodeC
  | _, node, 0 => node
  | start, node, steps + 1 =>
    bgsGuardChainF h ri ow lf tIdx (start + 1)
      (loNodeC (h (reqBgsGuard ri ow lf start tIdx node))) steps

theorem bgsGuardChainF_add (h : Hash) (ri ow lf : Nat) (tIdx : BitVec 64)
    (start : Nat) (node : NodeC) (a b : Nat) :
    bgsGuardChainF h ri ow lf tIdx (start + a) (bgsGuardChainF h ri ow lf tIdx start node a) b =
      bgsGuardChainF h ri ow lf tIdx start node (a + b) := by
  induction a generalizing start node with
  | zero => simp [bgsGuardChainF]
  | succ a ih =>
    simp only [bgsGuardChainF, Nat.succ_add]
    rw [show start + (a + 1) = (start + 1) + a by omega]
    exact ih (start + 1) _

def bgsEdgeChainF (h : Hash) (ri ow d idx : Nat) (tIdx : BitVec 64) :
    Nat → NodeC → Nat → NodeC
  | _, node, 0 => node
  | start, node, steps + 1 =>
    bgsEdgeChainF h ri ow d idx tIdx (start + 1)
      (loNodeC (h (reqBgsEdge ri ow d idx start tIdx node))) steps

theorem bgsEdgeChainF_add (h : Hash) (ri ow d idx : Nat) (tIdx : BitVec 64)
    (start : Nat) (node : NodeC) (a b : Nat) :
    bgsEdgeChainF h ri ow d idx tIdx (start + a) (bgsEdgeChainF h ri ow d idx tIdx start node a) b =
      bgsEdgeChainF h ri ow d idx tIdx start node (a + b) := by
  induction a generalizing start node with
  | zero => simp [bgsEdgeChainF]
  | succ a ih =>
    simp only [bgsEdgeChainF, Nat.succ_add]
    rw [show start + (a + 1) = (start + 1) + a by omega]
    exact ih (start + 1) _

def wotsChainF (h : Hash) (layer : Fin 4) (lf ch : Nat) (ta : BitVec 64) :
    Nat → NodeC → Nat → NodeC
  | _, node, 0 => node
  | start, node, steps + 1 =>
    wotsChainF h layer lf ch ta (start + 1)
      (loNodeC (h (reqWotsStep layer.val lf ch start ta node))) steps

theorem wotsChainF_add (h : Hash) (layer : Fin 4) (lf ch : Nat) (ta : BitVec 64)
    (start : Nat) (node : NodeC) (a b : Nat) :
    wotsChainF h layer lf ch ta (start + a) (wotsChainF h layer lf ch ta start node a) b =
      wotsChainF h layer lf ch ta start node (a + b) := by
  induction a generalizing start node with
  | zero => simp [wotsChainF]
  | succ a ih =>
    simp only [wotsChainF, Nat.succ_add]
    rw [show start + (a + 1) = (start + 1) + a by omega]
    exact ih (start + 1) _

/-! ### 12-Round Guardless/1-Guard Sparse De Bruijn BGS-CC Tree & Top Tree -/

def rowDepth (ri : Nat) : Nat := if ri = 11 then 3 else 4
def rowHasGuard (ri : Nat) : Bool := decide (ri = 5 ∨ ri = 11)

/-- Subtree node at height `k` (`0` = leaf, `rowDepth ri` = owner root) and index `p`. -/
def bgsSubtreeF (h : Hash) (skSeed : Node) (tIdx : BitVec 64) (ri ow : Nat)
    (nextRoot : Nat → NodeC) : Nat → Nat → NodeC
  | 0, p =>
    let gTop := if rowHasGuard ri then
      bgsGuardChainF h ri ow p tIdx 0 (loNodeC (h (reqPrfBgs ri ow p tIdx skSeed))) (rowCap ri (rowDepth ri))
    else zeroNodeC
    loNodeC (h (reqBgsLeaf ri ow p tIdx gTop (nextRoot p)))
  | k + 1, p =>
    let d := rowDepth ri - (k + 1)
    let l := bgsEdgeChainF h ri ow d (2 * p) tIdx 0 (bgsSubtreeF h skSeed tIdx ri ow nextRoot k (2 * p)) (rowCap ri d)
    let r := bgsEdgeChainF h ri ow d (2 * p + 1) tIdx 0 (bgsSubtreeF h skSeed tIdx ri ow nextRoot k (2 * p + 1)) (rowCap ri d)
    loNodeC (h (reqBgsMerge ri ow d p tIdx l r))

/-- Bottom-up owner root at reverse-round index `k` (`k = 0 ↦ ri = 11`, `k = 10 ↦ ri = 1`, `k = 11 ↦ ri = 0`). -/
def bgsRoundRootC (h : Hash) (skSeed : Node) (tIdx : BitVec 64) : Nat → Nat → NodeC
  | 0, ow => bgsSubtreeF h skSeed tIdx 11 ow (fun _ => zeroNodeC) 3 0
  | k + 1, ow =>
    let ri := 11 - (k + 1)
    bgsSubtreeF h skSeed tIdx ri ow
      (fun lf => bgsRoundRootC h skSeed tIdx k ((ow % 16) * 16 + lf)) 4 0

/-- Round-0 owner root kept in full `NodeC` (`5 * 2^126`) form (leaf of the 6-level BGS top tree). -/
def bgsTopLeafC (h : Hash) (skSeed : Node) (tIdx : BitVec 64) (u : Nat) : NodeC :=
  bgsSubtreeF h skSeed tIdx 0 u (fun lf => bgsRoundRootC h skSeed tIdx 10 ((u % 16) * 16 + lf)) 4 0

/-- Internal `NodeM` nodes of the 6-level binary BGS top tree (`k = 0 ↦ lvl = 5` merging two
    `NodeC` leaves via `reqBgsTopMerge5`, `k = 4 ↦ lvl = 1` root children). -/
def bgsTopNodeM (h : Hash) (skSeed : Node) (tIdx : BitVec 64) : Nat → Nat → NodeM
  | 0, p =>
    let l := bgsTopLeafC h skSeed tIdx (2 * p)
    let r := bgsTopLeafC h skSeed tIdx (2 * p + 1)
    loNodeM (h (reqBgsTopMerge5 p tIdx l r))
  | k + 1, p =>
    let l := bgsTopNodeM h skSeed tIdx k (2 * p)
    let r := bgsTopNodeM h skSeed tIdx k (2 * p + 1)
    loNodeM (h (reqBgsTopMerge (5 - (k + 1)) p tIdx l r))

/-- Full 256-bit BGS root (signed by Hypertree Layer 0). -/
def bgsRoot256F (h : Hash) (skSeed : Node) (tIdx : BitVec 64) : BitVec 256 :=
  h (reqBgsTopMerge 0 0 tIdx (bgsTopNodeM h skSeed tIdx 4 0) (bgsTopNodeM h skSeed tIdx 4 1))

def bgsSignUPath0F (h : Hash) (skSeed : Node) (tIdx : BitVec 64) (u : Nat) : NodeC :=
  bgsTopLeafC h skSeed tIdx (u ^^^ 1)

def bgsSignUPathF (h : Hash) (skSeed : Node) (tIdx : BitVec 64) (u : Nat) : Fin 5 → NodeM :=
  fun k => bgsTopNodeM h skSeed tIdx k.val ((u / 2 ^ (k.val + 1)) ^^^ 1)

def bgsSignRoundGL4F (h : Hash) (skSeed : Node) (tIdx : BitVec 64)
    (ri ow lf : Nat) (digs : Fin 4 → Nat) (nextRoot : Nat → NodeC) : Fin 4 → NodeC :=
  fun d =>
    let k := 3 - d.val
    let sibIdx := (lf / 2 ^ k) ^^^ 1
    bgsEdgeChainF h ri ow d.val sibIdx tIdx 0
      (bgsSubtreeF h skSeed tIdx ri ow nextRoot k sibIdx) (rowCap ri d.val - digs d)

def bgsSignRoundG4F (h : Hash) (skSeed : Node) (tIdx : BitVec 64)
    (ow lf : Nat) (digs : Fin 5 → Nat) (nextRoot : Nat → NodeC) : BgsRoundG4Sig :=
  { guard := bgsGuardChainF h 5 ow lf tIdx 0
      (loNodeC (h (reqPrfBgs 5 ow lf tIdx skSeed))) (capListG 4 - digs ⟨4, by decide⟩)
    edges := fun d =>
      let k := 3 - d.val
      let sibIdx := (lf / 2 ^ k) ^^^ 1
      bgsEdgeChainF h 5 ow d.val sibIdx tIdx 0
        (bgsSubtreeF h skSeed tIdx 5 ow nextRoot k sibIdx) (capListG d.val - digs ⟨d.val, by omega⟩) }

def bgsSignRoundG3F (h : Hash) (skSeed : Node) (tIdx : BitVec 64)
    (ow lf : Nat) (digs : Fin 4 → Nat) : BgsRoundG3Sig :=
  { guard := bgsGuardChainF h 11 ow lf tIdx 0
      (loNodeC (h (reqPrfBgs 11 ow lf tIdx skSeed))) (capListL 3 - digs ⟨3, by decide⟩)
    edges := fun d =>
      let k := 2 - d.val
      let sibIdx := (lf / 2 ^ k) ^^^ 1
      bgsEdgeChainF h 11 ow d.val sibIdx tIdx 0
        (bgsSubtreeF h skSeed tIdx 11 ow (fun _ => zeroNodeC) k sibIdx) (capListL d.val - digs ⟨d.val, by omega⟩) }

/-! ### BGS-CC Verification Climbs -/

private def bgsClimbStepC (h : Hash) (tIdx : BitVec 64) (ri ow lf d dig : Nat)
    (sibNode cur : NodeC) (k : Nat) : NodeC :=
  let myIdx := lf / 2 ^ k
  let sibIdx := myIdx ^^^ 1
  let myEnd := bgsEdgeChainF h ri ow d myIdx tIdx 0 cur (rowCap ri d)
  let sibEnd := bgsEdgeChainF h ri ow d sibIdx tIdx (rowCap ri d - dig) sibNode dig
  let p := if myIdx % 2 = 0 then (myEnd, sibEnd) else (sibEnd, myEnd)
  loNodeC (h (reqBgsMerge ri ow d (myIdx / 2) tIdx p.1 p.2))

def bgsClimbGL4C (h : Hash) (tIdx : BitVec 64) (ri ow lf : Nat)
    (digs : Fin 4 → Nat) (edges : Fin 4 → NodeC) (childRoot : NodeC) : NodeC :=
  let cur0 := loNodeC (h (reqBgsLeaf ri ow lf tIdx zeroNodeC childRoot))
  let cur1 := bgsClimbStepC h tIdx ri ow lf 3 (digs ⟨3, by decide⟩) (edges ⟨3, by decide⟩) cur0 0
  let cur2 := bgsClimbStepC h tIdx ri ow lf 2 (digs ⟨2, by decide⟩) (edges ⟨2, by decide⟩) cur1 1
  let cur3 := bgsClimbStepC h tIdx ri ow lf 1 (digs ⟨1, by decide⟩) (edges ⟨1, by decide⟩) cur2 2
  bgsClimbStepC h tIdx ri ow lf 0 (digs ⟨0, by decide⟩) (edges ⟨0, by decide⟩) cur3 3

def bgsClimbG4C (h : Hash) (tIdx : BitVec 64) (ow lf : Nat)
    (digs : Fin 5 → Nat) (sig : BgsRoundG4Sig) (childRoot : NodeC) : NodeC :=
  let gTop := bgsGuardChainF h 5 ow lf tIdx (capListG 4 - digs ⟨4, by decide⟩) sig.guard (digs ⟨4, by decide⟩)
  let cur0 := loNodeC (h (reqBgsLeaf 5 ow lf tIdx gTop childRoot))
  let cur1 := bgsClimbStepC h tIdx 5 ow lf 3 (digs ⟨3, by decide⟩) (sig.edges ⟨3, by decide⟩) cur0 0
  let cur2 := bgsClimbStepC h tIdx 5 ow lf 2 (digs ⟨2, by decide⟩) (sig.edges ⟨2, by decide⟩) cur1 1
  let cur3 := bgsClimbStepC h tIdx 5 ow lf 1 (digs ⟨1, by decide⟩) (sig.edges ⟨1, by decide⟩) cur2 2
  bgsClimbStepC h tIdx 5 ow lf 0 (digs ⟨0, by decide⟩) (sig.edges ⟨0, by decide⟩) cur3 3

def bgsClimbG3C (h : Hash) (tIdx : BitVec 64) (ow lf : Nat)
    (digs : Fin 4 → Nat) (sig : BgsRoundG3Sig) : NodeC :=
  let gTop := bgsGuardChainF h 11 ow lf tIdx (capListL 3 - digs ⟨3, by decide⟩) sig.guard (digs ⟨3, by decide⟩)
  let cur0 := loNodeC (h (reqBgsLeaf 11 ow lf tIdx gTop zeroNodeC))
  let cur1 := bgsClimbStepC h tIdx 11 ow lf 2 (digs ⟨2, by decide⟩) (sig.edges ⟨2, by decide⟩) cur0 0
  let cur2 := bgsClimbStepC h tIdx 11 ow lf 1 (digs ⟨1, by decide⟩) (sig.edges ⟨1, by decide⟩) cur1 1
  bgsClimbStepC h tIdx 11 ow lf 0 (digs ⟨0, by decide⟩) (sig.edges ⟨0, by decide⟩) cur2 2

def bgsVerifyTopClimbF (h : Hash) (tIdx : BitVec 64) (u : Nat)
    (uPath0 : NodeC) (uPath : Fin 5 → NodeM) (leaf : NodeC) : BitVec 256 :=
  let p0 := if u % 2 = 0 then (leaf, uPath0) else (uPath0, leaf)
  let c0 := loNodeM (h (reqBgsTopMerge5 (u / 2) tIdx p0.1 p0.2))
  let step (k : Fin 4) (cur : NodeM) : NodeM :=
    let idx := u / 2 ^ (k.val + 1)
    let p := if idx % 2 = 0 then (cur, uPath ⟨k.val, by omega⟩) else (uPath ⟨k.val, by omega⟩, cur)
    loNodeM (h (reqBgsTopMerge (4 - k.val) (idx / 2) tIdx p.1 p.2))
  let c1 := step ⟨0, by decide⟩ c0
  let c2 := step ⟨1, by decide⟩ c1
  let c3 := step ⟨2, by decide⟩ c2
  let c4 := step ⟨3, by decide⟩ c3
  let idx5 := u / 32
  let p5 := if idx5 % 2 = 0 then (c4, uPath ⟨4, by decide⟩) else (uPath ⟨4, by decide⟩, c4)
  h (reqBgsTopMerge 0 0 tIdx p5.1 p5.2)

def bgsVerifyF (h : Hash) (d : HMsgDecoded) (uPath0 : NodeC) (uPath : Fin 5 → NodeM)
    (bgs0 : Fin 4 → NodeC) (bgsHi : Fin 4 → Fin 4 → NodeC)
    (bgs5 : BgsRoundG4Sig) (bgsLo : Fin 5 → Fin 4 → NodeC) (bgsL : BgsRoundG3Sig) : BitVec 256 :=
  let tIdx := BitVec.ofNat 64 d.pos.val
  let c11 := bgsClimbG3C h tIdx (bgsOwner d ⟨11, by decide⟩).addr d.edge11.val (rlDigit d.rkL) bgsL
  let c10 := bgsClimbGL4C h tIdx 10 (bgsOwner d ⟨10, by decide⟩).addr (d.edges11 ⟨10, by decide⟩).val (rglDigit (d.rkGL ⟨8, by decide⟩)) (bgsLo ⟨4, by decide⟩) c11
  let c9  := bgsClimbGL4C h tIdx 9  (bgsOwner d ⟨9, by decide⟩).addr  (d.edges11 ⟨9, by decide⟩).val  (rglDigit (d.rkGL ⟨7, by decide⟩)) (bgsLo ⟨3, by decide⟩) c10
  let c8  := bgsClimbGL4C h tIdx 8  (bgsOwner d ⟨8, by decide⟩).addr  (d.edges11 ⟨8, by decide⟩).val  (rglDigit (d.rkGL ⟨6, by decide⟩)) (bgsLo ⟨2, by decide⟩) c9
  let c7  := bgsClimbGL4C h tIdx 7  (bgsOwner d ⟨7, by decide⟩).addr  (d.edges11 ⟨7, by decide⟩).val  (rglDigit (d.rkGL ⟨5, by decide⟩)) (bgsLo ⟨1, by decide⟩) c8
  let c6  := bgsClimbGL4C h tIdx 6  (bgsOwner d ⟨6, by decide⟩).addr  (d.edges11 ⟨6, by decide⟩).val  (rglDigit (d.rkGL ⟨4, by decide⟩)) (bgsLo ⟨0, by decide⟩) c7
  let c5  := bgsClimbG4C  h tIdx    (bgsOwner d ⟨5, by decide⟩).addr  (d.edges11 ⟨5, by decide⟩).val  (rgDigit d.rkG5)                     bgs5                   c6
  let c4  := bgsClimbGL4C h tIdx 4  (bgsOwner d ⟨4, by decide⟩).addr  (d.edges11 ⟨4, by decide⟩).val  (rglDigit (d.rkGL ⟨3, by decide⟩)) (bgsHi ⟨3, by decide⟩) c5
  let c3  := bgsClimbGL4C h tIdx 3  (bgsOwner d ⟨3, by decide⟩).addr  (d.edges11 ⟨3, by decide⟩).val  (rglDigit (d.rkGL ⟨2, by decide⟩)) (bgsHi ⟨2, by decide⟩) c4
  let c2  := bgsClimbGL4C h tIdx 2  (bgsOwner d ⟨2, by decide⟩).addr  (d.edges11 ⟨2, by decide⟩).val  (rglDigit (d.rkGL ⟨1, by decide⟩)) (bgsHi ⟨1, by decide⟩) c3
  let c1  := bgsClimbGL4C h tIdx 1  (bgsOwner d ⟨1, by decide⟩).addr  (d.edges11 ⟨1, by decide⟩).val  (rglDigit (d.rkGL ⟨0, by decide⟩)) (bgsHi ⟨0, by decide⟩) c2
  let leaf0 := bgsClimbGL4C h tIdx 0 d.uInit.val (d.edges11 ⟨0, by decide⟩).val (r0Digit d.rk0) bgs0 c1
  bgsVerifyTopClimbF h tIdx d.uInit.val uPath0 uPath leaf0

/-! ### 4-Layer Pure Power-of-2 XMSS with One-Pass WOTS+C Digest Carry -/

def wotsLeafF (h : Hash) (skSeed : Node) (layer : Fin 4) (ta : BitVec 64) (lf : Nat) : NodeM :=
  let ends : Fin (htL layer) → NodeC := fun c =>
    let sk0 := loNodeC (h (reqPrfWots layer.val lf c.val ta skSeed))
    wotsChainF h layer lf c.val ta 0 sk0 (htW layer - 1)
  loNodeM (h (reqWotsCompress (htL layer) (htL_le_23 layer) layer.val lf ta ends))

def xmssNodeMF (h : Hash) (skSeed : Node) (layer : Fin 4) (ta : BitVec 64) : Nat → Nat → NodeM
  | 0, p => wotsLeafF h skSeed layer ta p
  | k + 1, p =>
    let l := xmssNodeMF h skSeed layer ta k (2 * p)
    let r := xmssNodeMF h skSeed layer ta k (2 * p + 1)
    loNodeM (h (reqXmssNode layer.val (k + 1) p ta l r))

def xmssRoot256F (h : Hash) (skSeed : Node) (layer : Fin 4) (ta : BitVec 64) : BitVec 256 :=
  let h1 := htH layer - 1
  h (reqXmssNode layer.val (htH layer) 0 ta
    (xmssNodeMF h skSeed layer ta h1 0) (xmssNodeMF h skSeed layer ta h1 1))

def xmssAuthF (h : Hash) (skSeed : Node) (layer : Fin 4) (ta : BitVec 64) (lf : Nat) :
    Fin (htH layer) → NodeM :=
  fun k => xmssNodeMF h skSeed layer ta k.val ((lf / 2 ^ k.val) ^^^ 1)

/-- Carried target payload for layer `l` at position `pos`: low `htP l` bits of `auth[l][0]`. -/
def htTargetF (h : Hash) (skSeed : Node) (pos : Nat) (layer : Fin 4) : Nat :=
  carryTarget layer (xmssAuthF h skSeed layer (htTreeAddr pos layer) (htLeafIdx pos layer) (authZero layer))

theorem htTargetF_lt (h : Hash) (skSeed : Node) (pos : Nat) (layer : Fin 4) :
    htTargetF h skSeed pos layer < 2 ^ htP layer :=
  carryTarget_lt layer _

/-- Gate target at position `pos`: low 16 bits of the level-7 top-tree node on the other side of the
position's bit 36, `T7[((pos >>> 36) &&& 1) ^^^ 1]`; for `pos < 2^37` this is `auth[3][7]`
(`gcTgtF_eq_auth`). -/
def gcTgtF (h : Hash) (skSeed : Node) (pos : Nat) : Nat :=
  gcTarget (xmssNodeMF h skSeed ⟨3, by decide⟩ 0#64 7 (((pos / 2 ^ 36) % 2) ^^^ 1))

theorem gcTgtF_lt (h : Hash) (skSeed : Node) (pos : Nat) : gcTgtF h skSeed pos < 2 ^ GC_BITS :=
  gcTarget_lt _

/-- The top-tree leaf index's bit 7 is position bit 36. -/
theorem htLeafIdx_top_div (pos : Nat) : htLeafIdx pos ⟨3, by decide⟩ / 2 ^ 7 = (pos / 2 ^ 36) % 2 := by
  unfold htLeafIdx htShift htH
  have h1 : pos / 2 ^ 29 / 2 ^ 7 = pos / 2 ^ 36 := by rw [Nat.div_div_eq_div_mul, ← pow_add]
  have h2 : (pos / 2 ^ 29 % 2 ^ 8) / 2 ^ 7 = (pos / 2 ^ 29 / 2 ^ 7) % 2 := by omega
  rw [h2, h1]

/-- Two oracles that agree off the message-digest tags (`2` = `PRF_MSG`, `3` = `H_MSG`) build the same
WOTS chains. -/
theorem wotsChainF_congr_tags {h g : Hash} (agree : ∀ q, tagOf q ≠ 2 → tagOf q ≠ 3 → h q = g q)
    (layer : Fin 4) (lf ch : Nat) (ta : BitVec 64) :
    ∀ (start : Nat) (node : NodeC) (steps : Nat),
      wotsChainF h layer lf ch ta start node steps = wotsChainF g layer lf ch ta start node steps := by
  intro start node steps
  induction steps generalizing start node with
  | zero => rfl
  | succ n ih =>
    simp only [wotsChainF]
    rw [agree _ (by rw [tagOf_reqWotsStep]; decide) (by rw [tagOf_reqWotsStep]; decide), ih]

/-- Two oracles that agree off the message-digest tags build the same hypertree nodes. -/
theorem xmssNodeMF_congr_tags {h g : Hash} (agree : ∀ q, tagOf q ≠ 2 → tagOf q ≠ 3 → h q = g q)
    (skSeed : Node) (layer : Fin 4) (ta : BitVec 64) (k p : Nat) :
    xmssNodeMF h skSeed layer ta k p = xmssNodeMF g skSeed layer ta k p := by
  induction k generalizing p with
  | zero =>
    simp only [xmssNodeMF, wotsLeafF]
    have he : (fun c : Fin (htL layer) =>
        wotsChainF h layer p c.val ta 0 (loNodeC (h (reqPrfWots layer.val p c.val ta skSeed))) (htW layer - 1)) =
        (fun c => wotsChainF g layer p c.val ta 0 (loNodeC (g (reqPrfWots layer.val p c.val ta skSeed)))
          (htW layer - 1)) := by
      funext c
      rw [agree _ (by rw [tagOf_reqPrfWots]; decide) (by rw [tagOf_reqPrfWots]; decide),
        wotsChainF_congr_tags agree]
    rw [he, agree _ (by rw [tagOf_reqWotsCompress]; decide) (by rw [tagOf_reqWotsCompress]; decide)]
  | succ n ih =>
    simp only [xmssNodeMF]
    rw [ih (2 * p), ih (2 * p + 1),
      agree _ (by rw [tagOf_reqXmssNode]; decide) (by rw [tagOf_reqXmssNode]; decide)]

/-- The gate target depends only on the answers off the message-digest tags. -/
theorem gcTgtF_congr_tags {h g : Hash} (agree : ∀ q, tagOf q ≠ 2 → tagOf q ≠ 3 → h q = g q)
    (skSeed : Node) : gcTgtF h skSeed = gcTgtF g skSeed := by
  funext pos
  unfold gcTgtF
  rw [xmssNodeMF_congr_tags agree]

/-- For an in-range position the gate target is the low 16 bits of `auth[3][7]`. -/
theorem gcTgtF_eq_auth (h : Hash) (skSeed : Node) (pos : Nat) (hpos : pos < BGS_POS) :
    gcTgtF h skSeed pos =
      gcTarget (xmssAuthF h skSeed ⟨3, by decide⟩ (htTreeAddr pos ⟨3, by decide⟩)
        (htLeafIdx pos ⟨3, by decide⟩) gcIdx) := by
  unfold gcTgtF xmssAuthF gcIdx
  dsimp only
  rw [htTreeAddr_top_zero pos hpos, htLeafIdx_top_div]

/-- Table form of the gate target (definitional). -/
theorem gcTgtF_eq_node (h : Hash) (skSeed : Node) (pos : Nat) :
    gcTgtF h skSeed pos =
      gcTarget (xmssNodeMF h skSeed ⟨3, by decide⟩ 0#64 7 (((pos / 2 ^ 36) % 2) ^^^ 1)) := rfl

def xmssClimbMF (h : Hash) (layer : Fin 4) (lf : Nat) (ta : BitVec 64)
    (auth : Fin (htH layer) → NodeM) (leaf : NodeM) : (k : Nat) → k ≤ htH layer → NodeM
  | 0, _ => leaf
  | k + 1, hk =>
    let cur := xmssClimbMF h layer lf ta auth leaf k (by omega)
    let idx := lf / 2 ^ k
    let sib := auth ⟨k, by omega⟩
    let p := if idx % 2 = 0 then (cur, sib) else (sib, cur)
    loNodeM (h (reqXmssNode layer.val (k + 1) (idx / 2) ta p.1 p.2))

/-- Folded salt walk at gate target `tgt`: the first walk index whose answer passes the gate after
relabeling its 16 carry bits by the target of its decoded position. -/
def findFtsCtrF (h : Hash) (tgt : Nat → Nat) (baseSalt : Salt) (msg : Message) : Option Nat :=
  findCtrAux (fun i => hmsgAcceptT tgt (h (reqHMsgFolded (foldSalt baseSalt i) msg))) (FTS_MAX_CTR + 1) 0

def findWotsCtrF (h : Hash) (layer : Fin 4) (lf : Nat) (ta : BitVec 64) (childRoot : BitVec 256)
    (target : Nat) : Option Nat :=
  findCtrAux (fun c => wotsAcceptAns layer (h (reqWotsDigest layer.val lf c ta childRoot)) target)
    (htGm layer + 1) 0

def signHtLayerF (h : Hash) (skSeed : Node) (pos : Nat) (layer : Fin 4)
    (childRoot : BitVec 256) : Option (HtLayerSig layer × BitVec 256) :=
  let lf := htLeafIdx pos layer
  let ta := htTreeAddr pos layer
  let target := htTargetF h skSeed pos layer
  do
    let ctr ← findWotsCtrF h layer lf ta childRoot target
    let w := merkleWords (h (reqWotsDigest layer.val lf ctr ta childRoot))
    let wots : Fin (htL layer) → NodeC := fun c =>
      let d := extractDigitC layer w.1 w.2 c
      let sk0 := loNodeC (h (reqPrfWots layer.val lf c.val ta skSeed))
      wotsChainF h layer lf c.val ta 0 sk0 d
    let rawAuth := xmssAuthF h skSeed layer ta lf
    let auth : Fin (htH layer) → NodeM := fun k =>
      if k.val = 0 then carryClear layer (rawAuth k) else rawAuth k
    pure ({ wots := wots, auth := auth, ctr := BitVec.ofNat (htCtrBits layer) ctr },
      xmssRoot256F h skSeed layer ta)

def verifyHtLayer256F (h : Hash) (pos : Nat) (layer : Fin 4) (childRoot : BitVec 256)
    (ls : HtLayerSig layer) : Option (BitVec 256) :=
  let lf := htLeafIdx pos layer
  let ta := htTreeAddr pos layer
  if carryTarget layer (ls.auth (authZero layer)) ≠ 0 then none
  else
    let w := merkleWords (h (reqWotsDigest layer.val lf ls.ctr.toNat ta childRoot))
    if !wotsValidC layer w.1 w.2 then none
    else
      let auth := splicedAuth layer ls (payloadC layer w.1 w.2)
      let ends : Fin (htL layer) → NodeC := fun c =>
        let d := extractDigitC layer w.1 w.2 c
        wotsChainF h layer lf c.val ta d (ls.wots c) (htW layer - 1 - d)
      let leaf := loNodeM (h (reqWotsCompress (htL layer) (htL_le_23 layer) layer.val lf ta ends))
      let h1 := htH layer - 1
      let cur := xmssClimbMF h layer lf ta auth leaf h1 (Nat.sub_le ..)
      let idx := lf / 2 ^ h1
      let sib := auth ⟨h1, by have := htH_pos layer; omega⟩
      let p := if idx % 2 = 0 then (cur, sib) else (sib, cur)
      some (h (reqXmssNode layer.val (htH layer) 0 ta p.1 p.2))

def verifyHtLayerTopF (h : Hash) (pos : Nat) (childRoot : BitVec 256)
    (ls : HtLayerSig ⟨3, by decide⟩) : Option NodeM :=
  let l : Fin 4 := ⟨3, by decide⟩
  let lf := htLeafIdx pos l
  let ta := htTreeAddr pos l
  if carryTarget l (ls.auth (authZero l)) ≠ 0 then none
  else
    let w := merkleWords (h (reqWotsDigest 3 lf ls.ctr.toNat ta childRoot))
    if !wotsValidC l w.1 w.2 then none
    else
      let auth := splicedAuth l ls (payloadC l w.1 w.2)
      let ends : Fin (htL l) → NodeC := fun c =>
        let d := extractDigitC l w.1 w.2 c
        wotsChainF h l lf c.val ta d (ls.wots c) (htW l - 1 - d)
      let leaf := loNodeM (h (reqWotsCompress (htL l) (htL_le_23 l) 3 lf ta ends))
      some (xmssClimbMF h l lf ta auth leaf 8 (by decide))

/-! ### Top-Level `keygenF`, `signStructF`, `verifyStructF`, `signWireF`, `verifyWireF` -/

def keygenF (h : Hash) (sk : SecretKey) : PublicKey :=
  packNode16 (packNodeM (xmssNodeMF h (skSeedOf sk) ⟨3, by decide⟩ 0#64 8 0))

def signStructF (h : Hash) (sk : SecretKey) (msg : Message) : Option Sig :=
  let skSeed := skSeedOf sk
  let skPrf := skPrfOf sk
  let baseSalt := saltOf (h (reqPrfMsg skPrf msg))
  do
    let walkIdx ← findFtsCtrF h (gcTgtF h skSeed) baseSalt msg
    let salt := foldSalt baseSalt walkIdx
    let dec := decodeHMsg (h (reqHMsgFolded salt msg))
    let tIdx := BitVec.ofNat 64 dec.pos.val
    let rBgs := bgsRoot256F h skSeed tIdx
    let (ls0, r0) ← signHtLayerF h skSeed dec.pos.val ⟨0, by decide⟩ rBgs
    let (ls1, r1) ← signHtLayerF h skSeed dec.pos.val ⟨1, by decide⟩ r0
    let (ls2, r2) ← signHtLayerF h skSeed dec.pos.val ⟨2, by decide⟩ r1
    let (ls3, _r3) ← signHtLayerF h skSeed dec.pos.val ⟨3, by decide⟩ r2
    let uPath0 := bgsSignUPath0F h skSeed tIdx dec.uInit.val
    let uPath := bgsSignUPathF h skSeed tIdx dec.uInit.val
    let bgs0 := bgsSignRoundGL4F h skSeed tIdx 0 dec.uInit.val (dec.edges11 ⟨0, by decide⟩).val
      (r0Digit dec.rk0) (fun lf => bgsRoundRootC h skSeed tIdx 10 ((dec.uInit.val % 16) * 16 + lf))
    let bgsHi : Fin 4 → Fin 4 → NodeC := fun r =>
      let ri := r.val + 1
      let ow := (bgsOwner dec ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
      let lf := (dec.edges11 ⟨ri, by omega⟩).val
      let nextFn : Nat → NodeC := fun x => bgsRoundRootC h skSeed tIdx (9 - r.val) ((ow % 16) * 16 + x)
      bgsSignRoundGL4F h skSeed tIdx ri ow lf (rglDigit (dec.rkGL ⟨r.val, by omega⟩)) nextFn
    let ow5 := (bgsOwner dec ⟨5, by decide⟩).addr
    let bgs5 := bgsSignRoundG4F h skSeed tIdx ow5 (dec.edges11 ⟨5, by decide⟩).val
      (rgDigit dec.rkG5) (fun x => bgsRoundRootC h skSeed tIdx 5 ((ow5 % 16) * 16 + x))
    let bgsLo : Fin 5 → Fin 4 → NodeC := fun r =>
      let ri := r.val + 6
      let ow := (bgsOwner dec ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
      let lf := (dec.edges11 ⟨ri, by omega⟩).val
      let nextFn : Nat → NodeC := fun x => bgsRoundRootC h skSeed tIdx (4 - r.val) ((ow % 16) * 16 + x)
      bgsSignRoundGL4F h skSeed tIdx ri ow lf (rglDigit (dec.rkGL ⟨4 + r.val, by omega⟩)) nextFn
    let bgsL := bgsSignRoundG3F h skSeed tIdx (bgsOwner dec ⟨11, by decide⟩).addr dec.edge11.val
      (rlDigit dec.rkL)
    let htFn : (l : Fin 4) → HtLayerSig l
      | ⟨0, _⟩ => ls0
      | ⟨1, _⟩ => ls1
      | ⟨2, _⟩ => ls2
      | ⟨3, _⟩ => gcClearTop ls3
    pure { salt := salt, uPath0 := uPath0, uPath := uPath, bgs0 := bgs0, bgsHi := bgsHi,
           bgs5 := bgs5, bgsLo := bgsLo, bgsL := bgsL, ht := htFn, validTail := true }

def verifyStructF (h : Hash) (pk : PublicKey) (msg : Message) (s : Sig) : Bool :=
  if !s.validTail then false
  else
    let hmsg := h (reqHMsgFolded s.salt msg)
    if !hmsgAcceptLo hmsg then false
    else
      let dec := decodeHMsg hmsg
      let rBgs := bgsVerifyF h dec s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL
      match verifyHtLayer256F h dec.pos.val ⟨0, by decide⟩ rBgs (s.ht ⟨0, by decide⟩) with
      | none => false
      | some r0 =>
        match verifyHtLayer256F h dec.pos.val ⟨1, by decide⟩ r0 (s.ht ⟨1, by decide⟩) with
        | none => false
        | some r1 =>
          match verifyHtLayer256F h dec.pos.val ⟨2, by decide⟩ r1 (s.ht ⟨2, by decide⟩) with
          | none => false
          | some r2 =>
            match verifyHtLayerTopF h dec.pos.val r2 (gcSpliceTop (s.ht ⟨3, by decide⟩) (hmsgC16 hmsg)) with
            | none => false
            | some pkNode => decide (packNode16 (packNodeM pkNode) = pk)

def signWireF [WireCodec] (h : Hash) (sk : SecretKey) (msg : Message) : Option (Bytes SIG_BYTES) :=
  (signStructF h sk msg).map WireCodec.encodeSig

def verifyWireF [WireCodec] (h : Hash) (pk : PublicKey) (msg : Message) (raw : Bytes SIG_BYTES) : Bool :=
  verifyStructF h pk msg (WireCodec.decodeSig raw)

/-! ### Deterministic Correctness (`verify_sign_eq_true`, `signStructF_wellFormed`) -/

private theorem xor_one_pair (a : Nat) :
    (if a % 2 = 0 then (a, a ^^^ 1) else (a ^^^ 1, a)) = (2 * (a / 2), 2 * (a / 2) + 1) := by
  have hx0 : ∀ k, (2 * k) ^^^ 1 = 2 * k + 1 := by
    intro k; apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ m =>
      have h1 : Nat.testBit 1 (m + 1) = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have : 1 < 2 ^ (m + 1) := by
          have : 2 ≤ 2 ^ (m + 1) := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_pos m)
          omega
        simp [Nat.div_eq_of_lt this]
      have heq : (2 * k + 1) / 2 ^ (m + 1) = (2 * k) / 2 ^ (m + 1) := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        congr 1; omega
      rw [h1, Bool.xor_false]
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, heq]
  have hx1 : ∀ k, (2 * k + 1) ^^^ 1 = 2 * k := by
    intro k
    have := congrArg (· ^^^ 1) (hx0 k)
    simpa [Nat.xor_assoc] using this.symm
  have hdm := Nat.div_add_mod a 2
  by_cases h : a % 2 = 0
  · have ha : a = 2 * (a / 2) := by omega
    simp only [h, ↓reduceIte]; conv_lhs => rw [ha]; rw [hx0]
  · have ha : a = 2 * (a / 2) + 1 := by omega
    simp only [h, ↓reduceIte]; conv_lhs => rw [ha]; rw [hx1]

private theorem merge_pair_eq {α : Type} (f : Nat → α) (a : Nat) :
    (if a % 2 = 0 then (f a, f (a ^^^ 1)) else (f (a ^^^ 1), f a)) =
    (f (2 * (a / 2)), f (2 * (a / 2) + 1)) := by
  have hpair := xor_one_pair a
  by_cases h : a % 2 = 0
  · simp only [h, ↓reduceIte] at hpair ⊢
    exact Prod.ext (congrArg f (Prod.mk.inj hpair).1) (congrArg f (Prod.mk.inj hpair).2)
  · simp only [h, ↓reduceIte] at hpair ⊢
    exact Prod.ext (congrArg f (Prod.mk.inj hpair).1) (congrArg f (Prod.mk.inj hpair).2)

private theorem bgsSubtreeF_climbGL4 (h : Hash) (skSeed : Node) (tIdx : BitVec 64)
    (ri ow lf : Nat) (hri11 : ri ≠ 11) (hri5 : ri ≠ 5) (hlf : lf < 16)
    (digs : Fin 4 → Nat) (hle : ∀ j : Fin 4, digs j ≤ rowCap ri j.val)
    (nextRoot : Nat → NodeC) :
    bgsClimbGL4C h tIdx ri ow lf digs (bgsSignRoundGL4F h skSeed tIdx ri ow lf digs nextRoot) (nextRoot lf) =
    bgsSubtreeF h skSeed tIdx ri ow nextRoot 4 0 := by
  unfold bgsClimbGL4C bgsSignRoundGL4F
  dsimp only
  have hr4 : rowDepth ri = 4 := by simp [rowDepth, hri11]
  have hgF : rowHasGuard ri = false := by simp [rowHasGuard, hri5, hri11]
  have hleaf : loNodeC (h (reqBgsLeaf ri ow lf tIdx zeroNodeC (nextRoot lf))) =
      bgsSubtreeF h skSeed tIdx ri ow nextRoot 0 (lf / 2 ^ 0) := by
    rw [show lf / 2 ^ 0 = lf by simp]
    unfold bgsSubtreeF
    rw [hgF]
    rfl
  rw [hleaf]
  have hstep (k : Nat) (hk : k < 4) :
      bgsClimbStepC h tIdx ri ow lf (3 - k) (digs ⟨3 - k, by omega⟩)
        (bgsEdgeChainF h ri ow (3 - k) ((lf / 2 ^ (3 - (3 - k))) ^^^ 1) tIdx 0
          (bgsSubtreeF h skSeed tIdx ri ow nextRoot (3 - (3 - k)) ((lf / 2 ^ (3 - (3 - k))) ^^^ 1))
          (rowCap ri (3 - k) - digs ⟨3 - k, by omega⟩))
        (bgsSubtreeF h skSeed tIdx ri ow nextRoot k (lf / 2 ^ k)) k =
      bgsSubtreeF h skSeed tIdx ri ow nextRoot (k + 1) ((lf / 2 ^ k) / 2) := by
    unfold bgsClimbStepC; dsimp only
    have hk' : 3 - (3 - k) = k := by omega
    rw [hk']
    have hadd := bgsEdgeChainF_add h ri ow (3 - k) ((lf / 2 ^ k) ^^^ 1) tIdx 0
      (bgsSubtreeF h skSeed tIdx ri ow nextRoot k ((lf / 2 ^ k) ^^^ 1))
      (rowCap ri (3 - k) - digs ⟨3 - k, by omega⟩) (digs ⟨3 - k, by omega⟩)
    rw [Nat.zero_add, Nat.sub_add_cancel (hle ⟨3 - k, by omega⟩)] at hadd
    rw [hadd, merge_pair_eq (fun x => bgsEdgeChainF h ri ow (3 - k) x tIdx 0
      (bgsSubtreeF h skSeed tIdx ri ow nextRoot k x) (rowCap ri (3 - k))) (lf / 2 ^ k)]
    have hsub : 4 - (k + 1) = 3 - k := by omega
    conv_rhs => unfold bgsSubtreeF; dsimp only
    rw [hr4, hsub]
  have h0 := hstep 0 (by decide)
  have h1 := hstep 1 (by decide)
  have h2 := hstep 2 (by decide)
  have h3 := hstep 3 (by decide)
  have hd1 : lf / 2 ^ 0 / 2 = lf / 2 ^ 1 := by simp
  have hd2 : lf / 2 ^ 1 / 2 = lf / 2 ^ 2 := by rw [Nat.div_div_eq_div_mul]; rfl
  have hd3 : lf / 2 ^ 2 / 2 = lf / 2 ^ 3 := by rw [Nat.div_div_eq_div_mul]; rfl
  have hd4 : lf / 2 ^ 3 / 2 = 0 := by rw [Nat.div_div_eq_div_mul]; exact Nat.div_eq_of_lt hlf
  rw [h0, hd1, h1, hd2, h2, hd3, h3, hd4]

private theorem bgsSubtreeF_climbG4 (h : Hash) (skSeed : Node) (tIdx : BitVec 64)
    (ow lf : Nat) (hlf : lf < 16)
    (digs : Fin 5 → Nat) (hle : ∀ j : Fin 5, digs j ≤ capListG j.val)
    (nextRoot : Nat → NodeC) :
    bgsClimbG4C h tIdx ow lf digs (bgsSignRoundG4F h skSeed tIdx ow lf digs nextRoot) (nextRoot lf) =
    bgsSubtreeF h skSeed tIdx 5 ow nextRoot 4 0 := by
  unfold bgsClimbG4C bgsSignRoundG4F
  have hrc5 : rowCap 5 = capListG := funext fun _ => rfl
  dsimp only
  have hg := bgsGuardChainF_add h 5 ow lf tIdx 0
    (loNodeC (h (reqPrfBgs 5 ow lf tIdx skSeed)))
    (capListG 4 - digs ⟨4, by decide⟩) (digs ⟨4, by decide⟩)
  rw [Nat.zero_add, Nat.sub_add_cancel (hle ⟨4, by decide⟩)] at hg
  rw [hg]
  have hleaf : loNodeC (h (reqBgsLeaf 5 ow lf tIdx
      (bgsGuardChainF h 5 ow lf tIdx 0 (loNodeC (h (reqPrfBgs 5 ow lf tIdx skSeed))) (capListG 4))
      (nextRoot lf))) = bgsSubtreeF h skSeed tIdx 5 ow nextRoot 0 (lf / 2 ^ 0) := by
    rw [show lf / 2 ^ 0 = lf by simp]
    simp [bgsSubtreeF, rowHasGuard, rowDepth, rowCap]
  rw [hleaf]
  have hstep (k : Nat) (hk : k < 4) :
      bgsClimbStepC h tIdx 5 ow lf (3 - k) (digs ⟨3 - k, by omega⟩)
        (bgsEdgeChainF h 5 ow (3 - k) ((lf / 2 ^ (3 - (3 - k))) ^^^ 1) tIdx 0
          (bgsSubtreeF h skSeed tIdx 5 ow nextRoot (3 - (3 - k)) ((lf / 2 ^ (3 - (3 - k))) ^^^ 1))
          (capListG (3 - k) - digs ⟨3 - k, by omega⟩))
        (bgsSubtreeF h skSeed tIdx 5 ow nextRoot k (lf / 2 ^ k)) k =
      bgsSubtreeF h skSeed tIdx 5 ow nextRoot (k + 1) ((lf / 2 ^ k) / 2) := by
    unfold bgsClimbStepC; dsimp only
    have hk' : 3 - (3 - k) = k := by omega
    rw [hk', hrc5]
    have hadd := bgsEdgeChainF_add h 5 ow (3 - k) ((lf / 2 ^ k) ^^^ 1) tIdx 0
      (bgsSubtreeF h skSeed tIdx 5 ow nextRoot k ((lf / 2 ^ k) ^^^ 1))
      (capListG (3 - k) - digs ⟨3 - k, by omega⟩) (digs ⟨3 - k, by omega⟩)
    rw [Nat.zero_add, Nat.sub_add_cancel (hle ⟨3 - k, by omega⟩)] at hadd
    rw [hadd, merge_pair_eq (fun x => bgsEdgeChainF h 5 ow (3 - k) x tIdx 0
      (bgsSubtreeF h skSeed tIdx 5 ow nextRoot k x) (capListG (3 - k))) (lf / 2 ^ k)]
    have hsub : 4 - (k + 1) = 3 - k := by omega
    have hrd5 : rowDepth 5 = 4 := rfl
    conv_rhs => unfold bgsSubtreeF; dsimp only
    rw [hrd5, hsub, hrc5]
  have h0 := hstep 0 (by decide)
  have h1 := hstep 1 (by decide)
  have h2 := hstep 2 (by decide)
  have h3 := hstep 3 (by decide)
  have hd1 : lf / 2 ^ 0 / 2 = lf / 2 ^ 1 := by simp
  have hd2 : lf / 2 ^ 1 / 2 = lf / 2 ^ 2 := by rw [Nat.div_div_eq_div_mul]; rfl
  have hd3 : lf / 2 ^ 2 / 2 = lf / 2 ^ 3 := by rw [Nat.div_div_eq_div_mul]; rfl
  have hd4 : lf / 2 ^ 3 / 2 = 0 := by rw [Nat.div_div_eq_div_mul]; exact Nat.div_eq_of_lt hlf
  rw [h0, hd1, h1, hd2, h2, hd3, h3, hd4]

private theorem bgsSubtreeF_climbG3 (h : Hash) (skSeed : Node) (tIdx : BitVec 64)
    (ow lf : Nat) (hlf : lf < 8)
    (digs : Fin 4 → Nat) (hle : ∀ j : Fin 4, digs j ≤ capListL j.val) :
    bgsClimbG3C h tIdx ow lf digs (bgsSignRoundG3F h skSeed tIdx ow lf digs) =
    bgsRoundRootC h skSeed tIdx 0 ow := by
  unfold bgsClimbG3C bgsSignRoundG3F bgsRoundRootC
  have hrc11 : rowCap 11 = capListL := funext fun _ => rfl
  dsimp only
  have hg := bgsGuardChainF_add h 11 ow lf tIdx 0
    (loNodeC (h (reqPrfBgs 11 ow lf tIdx skSeed)))
    (capListL 3 - digs ⟨3, by decide⟩) (digs ⟨3, by decide⟩)
  rw [Nat.zero_add, Nat.sub_add_cancel (hle ⟨3, by decide⟩)] at hg
  rw [hg]
  have hleaf : loNodeC (h (reqBgsLeaf 11 ow lf tIdx
      (bgsGuardChainF h 11 ow lf tIdx 0 (loNodeC (h (reqPrfBgs 11 ow lf tIdx skSeed))) (capListL 3))
      zeroNodeC)) = bgsSubtreeF h skSeed tIdx 11 ow (fun _ => zeroNodeC) 0 (lf / 2 ^ 0) := by
    rw [show lf / 2 ^ 0 = lf by simp]
    simp [bgsSubtreeF, rowHasGuard, rowDepth, rowCap]
  rw [hleaf]
  have hstep (k : Nat) (hk : k < 3) :
      bgsClimbStepC h tIdx 11 ow lf (2 - k) (digs ⟨2 - k, by omega⟩)
        (bgsEdgeChainF h 11 ow (2 - k) ((lf / 2 ^ (2 - (2 - k))) ^^^ 1) tIdx 0
          (bgsSubtreeF h skSeed tIdx 11 ow (fun _ => zeroNodeC) (2 - (2 - k)) ((lf / 2 ^ (2 - (2 - k))) ^^^ 1))
          (capListL (2 - k) - digs ⟨2 - k, by omega⟩))
        (bgsSubtreeF h skSeed tIdx 11 ow (fun _ => zeroNodeC) k (lf / 2 ^ k)) k =
      bgsSubtreeF h skSeed tIdx 11 ow (fun _ => zeroNodeC) (k + 1) ((lf / 2 ^ k) / 2) := by
    unfold bgsClimbStepC; dsimp only
    have hk' : 2 - (2 - k) = k := by omega
    rw [hk', hrc11]
    have hadd := bgsEdgeChainF_add h 11 ow (2 - k) ((lf / 2 ^ k) ^^^ 1) tIdx 0
      (bgsSubtreeF h skSeed tIdx 11 ow (fun _ => zeroNodeC) k ((lf / 2 ^ k) ^^^ 1))
      (capListL (2 - k) - digs ⟨2 - k, by omega⟩) (digs ⟨2 - k, by omega⟩)
    rw [Nat.zero_add, Nat.sub_add_cancel (hle ⟨2 - k, by omega⟩)] at hadd
    rw [hadd, merge_pair_eq (fun x => bgsEdgeChainF h 11 ow (2 - k) x tIdx 0
      (bgsSubtreeF h skSeed tIdx 11 ow (fun _ => zeroNodeC) k x) (capListL (2 - k))) (lf / 2 ^ k)]
    have hsub : 3 - (k + 1) = 2 - k := by omega
    have hrd11 : rowDepth 11 = 3 := rfl
    conv_rhs => unfold bgsSubtreeF; dsimp only
    rw [hrd11, hsub, hrc11]
  have h0 := hstep 0 (by decide)
  have h1 := hstep 1 (by decide)
  have h2 := hstep 2 (by decide)
  have hd1 : lf / 2 ^ 0 / 2 = lf / 2 ^ 1 := by simp
  have hd2 : lf / 2 ^ 1 / 2 = lf / 2 ^ 2 := by rw [Nat.div_div_eq_div_mul]; rfl
  have hd3 : lf / 2 ^ 2 / 2 = 0 := by rw [Nat.div_div_eq_div_mul]; exact Nat.div_eq_of_lt hlf
  rw [h0, hd1, h1, hd2, h2, hd3]

private theorem bgsVerifyTopClimbF_eq (h : Hash) (skSeed : Node) (tIdx : BitVec 64)
    (u : Nat) (hu : u < 64) :
    bgsVerifyTopClimbF h tIdx u (bgsSignUPath0F h skSeed tIdx u)
      (bgsSignUPathF h skSeed tIdx u) (bgsTopLeafC h skSeed tIdx u) =
    bgsRoot256F h skSeed tIdx := by
  unfold bgsVerifyTopClimbF bgsSignUPath0F bgsSignUPathF bgsRoot256F
  have h0 :
      let p0 := if u % 2 = 0 then (bgsTopLeafC h skSeed tIdx u, bgsTopLeafC h skSeed tIdx (u ^^^ 1))
                else (bgsTopLeafC h skSeed tIdx (u ^^^ 1), bgsTopLeafC h skSeed tIdx u)
      loNodeM (h (reqBgsTopMerge5 (u / 2) tIdx p0.1 p0.2)) =
      bgsTopNodeM h skSeed tIdx 0 (u / 2) := by
    dsimp only
    rw [merge_pair_eq (fun x => bgsTopLeafC h skSeed tIdx x) u]
    rfl
  have hstep (k : Nat) (hk : k < 4) :
      let idx := u / 2 ^ (k + 1)
      let cur := bgsTopNodeM h skSeed tIdx k idx
      let sib := bgsTopNodeM h skSeed tIdx k (idx ^^^ 1)
      let p := if idx % 2 = 0 then (cur, sib) else (sib, cur)
      loNodeM (h (reqBgsTopMerge (4 - k) (idx / 2) tIdx p.1 p.2)) =
      bgsTopNodeM h skSeed tIdx (k + 1) (idx / 2) := by
    dsimp only
    rw [merge_pair_eq (fun x => bgsTopNodeM h skSeed tIdx k x) (u / 2 ^ (k + 1))]
    have hsub : 5 - (k + 1) = 4 - k := by omega
    simp only [bgsTopNodeM]; rw [hsub]
  have h1 := hstep 0 (by decide)
  have h2 := hstep 1 (by decide)
  have h3 := hstep 2 (by decide)
  have h4 := hstep 3 (by decide)
  dsimp only
  rw [h0]
  have hd1 : u / 2 ^ 1 = u / 2 := by simp
  have hd2 : u / 2 / 2 = u / 2 ^ 2 := by rw [Nat.div_div_eq_div_mul]; rfl
  have hd3 : u / 2 ^ 2 / 2 = u / 2 ^ 3 := by rw [Nat.div_div_eq_div_mul]; rfl
  have hd4 : u / 2 ^ 3 / 2 = u / 2 ^ 4 := by rw [Nat.div_div_eq_div_mul]; rfl
  have hd5 : u / 2 ^ 4 / 2 = u / 32 := by rw [Nat.div_div_eq_div_mul]; rfl
  rw [← hd1, h1, hd1, hd2, h2, hd3, h3, hd4, h4, hd5]
  have hmp := merge_pair_eq (fun x => bgsTopNodeM h skSeed tIdx 4 x) (u / 32)
  have hd6 : (u / 32) / 2 = 0 := by omega
  rw [hd6] at hmp
  rw [show (3 + 1 : Nat) = 4 by decide, show (2 ^ 5 : Nat) = 32 by decide]
  rw [hmp]

private theorem xmssClimbMF_eq (h : Hash) (skSeed : Node) (layer : Fin 4) (ta : BitVec 64)
    (lf : Nat) (k : Nat) (hk : k ≤ htH layer) :
    xmssClimbMF h layer lf ta (xmssAuthF h skSeed layer ta lf)
      (wotsLeafF h skSeed layer ta lf) k hk =
    xmssNodeMF h skSeed layer ta k (lf / 2 ^ k) := by
  induction k with
  | zero => simp [xmssClimbMF, xmssNodeMF]
  | succ k ih =>
    unfold xmssClimbMF
    dsimp only
    rw [ih (by omega)]
    unfold xmssAuthF
    rw [merge_pair_eq (fun x => xmssNodeMF h skSeed layer ta k x) (lf / 2 ^ k)]
    have hdiv : (lf / 2 ^ k) / 2 = lf / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    rw [hdiv]
    rfl

/-- A layer signature's authentication nodes other than `auth[l][0]` are the raw tree nodes. -/
theorem signHtLayerF_auth (h : Hash) (skSeed : Node) (pos : Nat) (layer : Fin 4)
    (childRoot : BitVec 256) (ls : HtLayerSig layer) (r : BitVec 256)
    (hs : signHtLayerF h skSeed pos layer childRoot = some (ls, r)) (k : Fin (htH layer))
    (hk : k.val ≠ 0) :
    ls.auth k = xmssAuthF h skSeed layer (htTreeAddr pos layer) (htLeafIdx pos layer) k := by
  unfold signHtLayerF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  cases hfc : findWotsCtrF h layer (htLeafIdx pos layer) (htTreeAddr pos layer) childRoot
      (htTargetF h skSeed pos layer) with
  | none => rw [hfc] at hs; simp at hs
  | some ctr =>
    rw [hfc] at hs; injection hs with hp
    have hls : ls = _ := (Prod.mk.inj hp).1.symm
    subst hls
    exact if_neg hk

private theorem signHtLayerF_cleared (h : Hash) (skSeed : Node) (pos : Nat) (layer : Fin 4)
    (childRoot : BitVec 256) (ls : HtLayerSig layer) (r : BitVec 256)
    (hs : signHtLayerF h skSeed pos layer childRoot = some (ls, r)) :
    carryTarget layer (ls.auth (authZero layer)) = 0 ∧ ls.ctr.toNat < htCtrCap layer := by
  unfold signHtLayerF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  cases hfc : findWotsCtrF h layer (htLeafIdx pos layer) (htTreeAddr pos layer) childRoot
      (htTargetF h skSeed pos layer) with
  | none => rw [hfc] at hs; simp at hs
  | some ctr =>
    rw [hfc] at hs; injection hs with hp
    have hls : ls = _ := (Prod.mk.inj hp).1.symm
    subst hls
    have hspec := findCtrAux_spec _ (htGm layer + 1) 0 ctr hfc
    have hcap : ctr < htCtrCap layer := by
      have := hspec.2.1; unfold htGm at this; have := htCtrCap_pos layer; omega
    have hbits : ctr < 2 ^ htCtrBits layer := lt_of_lt_of_le hcap (htCtrCap_le_bits layer)
    refine ⟨carryTarget_carryClear layer _, ?_⟩
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbits] using hcap

private theorem verifyHtLayer256F_sign (h : Hash) (skSeed : Node) (pos : Nat) (layer : Fin 4)
    (childRoot : BitVec 256) (ls : HtLayerSig layer) (r : BitVec 256)
    (hs : signHtLayerF h skSeed pos layer childRoot = some (ls, r)) :
    verifyHtLayer256F h pos layer childRoot ls = some r := by
  unfold signHtLayerF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  cases hfc : findWotsCtrF h layer (htLeafIdx pos layer) (htTreeAddr pos layer) childRoot
      (htTargetF h skSeed pos layer) with
  | none => rw [hfc] at hs; simp at hs
  | some ctr =>
    rw [hfc] at hs; injection hs with hp
    have hls : ls = _ := (Prod.mk.inj hp).1.symm
    have hr : r = _ := (Prod.mk.inj hp).2.symm
    subst hls; subst hr
    have hspec := findCtrAux_spec _ (htGm layer + 1) 0 ctr hfc
    have hctr_lt : ctr < 2 ^ htCtrBits layer := by
      have := hspec.2.1; unfold htGm at this
      have hpos := htCtrCap_pos layer
      have hle := htCtrCap_le_bits layer
      omega
    have hctr_eq : (BitVec.ofNat (htCtrBits layer) ctr).toNat = ctr := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctr_lt]
    have hacc : wotsAcceptAns layer (h (reqWotsDigest layer.val (htLeafIdx pos layer) ctr
        (htTreeAddr pos layer) childRoot)) (htTargetF h skSeed pos layer) = true := hspec.2.2.1
    unfold wotsAcceptAns wotsAcceptC at hacc
    have hvalid : wotsValidC layer
        (merkleWords (h (reqWotsDigest layer.val (htLeafIdx pos layer) ctr (htTreeAddr pos layer) childRoot))).1
        (merkleWords (h (reqWotsDigest layer.val (htLeafIdx pos layer) ctr (htTreeAddr pos layer) childRoot))).2 = true :=
      (Bool.and_eq_true _ _ |>.mp hacc).1
    have hpay : payloadC layer
        (merkleWords (h (reqWotsDigest layer.val (htLeafIdx pos layer) ctr (htTreeAddr pos layer) childRoot))).1
        (merkleWords (h (reqWotsDigest layer.val (htLeafIdx pos layer) ctr (htTreeAddr pos layer) childRoot))).2 =
        htTargetF h skSeed pos layer :=
      decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hacc).2
    unfold verifyHtLayer256F
    dsimp only
    rw [hctr_eq]
    have hcl : carryTarget layer (if (authZero layer).val = 0 then carryClear layer
        (xmssAuthF h skSeed layer (htTreeAddr pos layer) (htLeafIdx pos layer) (authZero layer))
        else xmssAuthF h skSeed layer (htTreeAddr pos layer) (htLeafIdx pos layer) (authZero layer)) = 0 := by
      have hz : (authZero layer).val = 0 := rfl
      rw [if_pos hz]; exact carryTarget_carryClear layer _
    rw [if_neg (by rw [hcl]; exact not_not.mpr rfl)]
    rw [if_neg (by rw [hvalid]; decide)]
    have hauth : ∀ w c, splicedAuth layer
        { wots := w, auth := fun k => if k.val = 0 then carryClear layer (xmssAuthF h skSeed layer
            (htTreeAddr pos layer) (htLeafIdx pos layer) k) else xmssAuthF h skSeed layer
            (htTreeAddr pos layer) (htLeafIdx pos layer) k, ctr := c }
        (payloadC layer (merkleWords (h (reqWotsDigest layer.val (htLeafIdx pos layer) ctr
          (htTreeAddr pos layer) childRoot))).1
          (merkleWords (h (reqWotsDigest layer.val (htLeafIdx pos layer) ctr
          (htTreeAddr pos layer) childRoot))).2) =
        xmssAuthF h skSeed layer (htTreeAddr pos layer) (htLeafIdx pos layer) := by
      intro w c
      funext k
      unfold splicedAuth; dsimp only
      by_cases hk0 : k.val = 0
      · have hkz : k = authZero layer := Fin.ext hk0
        rw [if_pos hk0, if_pos hk0, hpay, hkz]
        exact carrySplice_carryClear layer _
      · rw [if_neg hk0, if_neg hk0]
    rw [hauth]
    have hends :
        (fun c : Fin (htL layer) =>
          let w := merkleWords (h (reqWotsDigest layer.val (htLeafIdx pos layer) ctr (htTreeAddr pos layer) childRoot))
          let d := extractDigitC layer w.1 w.2 c
          wotsChainF h layer (htLeafIdx pos layer) c.val (htTreeAddr pos layer) d
            (wotsChainF h layer (htLeafIdx pos layer) c.val (htTreeAddr pos layer) 0
              (loNodeC (h (reqPrfWots layer.val (htLeafIdx pos layer) c.val (htTreeAddr pos layer) skSeed))) d)
            (htW layer - 1 - d)) =
        (fun c : Fin (htL layer) =>
          wotsChainF h layer (htLeafIdx pos layer) c.val (htTreeAddr pos layer) 0
            (loNodeC (h (reqPrfWots layer.val (htLeafIdx pos layer) c.val (htTreeAddr pos layer) skSeed)))
            (htW layer - 1)) := by
      funext c; dsimp only
      set w := merkleWords (h (reqWotsDigest layer.val (htLeafIdx pos layer) ctr (htTreeAddr pos layer) childRoot))
      set d := extractDigitC layer w.1 w.2 c
      have hdlt : d ≤ htW layer - 1 := extractDigitC_le_max layer w.1 w.2 hvalid c
      have hadd := wotsChainF_add h layer (htLeafIdx pos layer) c.val (htTreeAddr pos layer) 0
        (loNodeC (h (reqPrfWots layer.val (htLeafIdx pos layer) c.val (htTreeAddr pos layer) skSeed)))
        d (htW layer - 1 - d)
      rw [Nat.zero_add, Nat.add_sub_cancel' hdlt] at hadd
      exact hadd
    rw [hends]
    apply congrArg some
    have hleaf_eq :
        loNodeM (h (reqWotsCompress (htL layer) (htL_le_23 layer) layer.val (htLeafIdx pos layer)
          (htTreeAddr pos layer)
          (fun c => wotsChainF h layer (htLeafIdx pos layer) c.val (htTreeAddr pos layer) 0
            (loNodeC (h (reqPrfWots layer.val (htLeafIdx pos layer) c.val (htTreeAddr pos layer) skSeed)))
            (htW layer - 1)))) =
        wotsLeafF h skSeed layer (htTreeAddr pos layer) (htLeafIdx pos layer) := rfl
    rw [hleaf_eq, xmssClimbMF_eq]
    unfold xmssRoot256F xmssAuthF
    have hlf_lt : htLeafIdx pos layer < 2 ^ htH layer := by
      unfold htLeafIdx; exact Nat.mod_lt _ (by positivity)
    set h1 := htH layer - 1
    have hhpos : 1 ≤ htH layer := htH_pos layer
    have hpow : 2 ^ htH layer = 2 ^ h1 * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hhpos]
    set a := htLeafIdx pos layer / 2 ^ h1
    have ha_lt2 : a < 2 := Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hlf_lt)
    have hmp := merge_pair_eq (fun x => xmssNodeMF h skSeed layer (htTreeAddr pos layer) h1 x) a
    have ha_div : a / 2 = 0 := Nat.div_eq_of_lt ha_lt2
    rw [ha_div] at hmp
    rw [hmp]

private theorem verifyHtLayerTopF_sign (h : Hash) (skSeed : Node) (pos : Nat) (hpos : pos < BGS_POS)
    (childRoot : BitVec 256) (ls : HtLayerSig ⟨3, by decide⟩) (r : BitVec 256)
    (hs : signHtLayerF h skSeed pos ⟨3, by decide⟩ childRoot = some (ls, r)) :
    verifyHtLayerTopF h pos childRoot ls = some (xmssNodeMF h skSeed ⟨3, by decide⟩ 0#64 8 0) := by
  unfold signHtLayerF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  cases hfc : findWotsCtrF h ⟨3, by decide⟩ (htLeafIdx pos ⟨3, by decide⟩)
      (htTreeAddr pos ⟨3, by decide⟩) childRoot (htTargetF h skSeed pos ⟨3, by decide⟩) with
  | none => rw [hfc] at hs; simp at hs
  | some ctr =>
    rw [hfc] at hs; injection hs with hp
    have hls : ls = _ := (Prod.mk.inj hp).1.symm
    subst hls
    have hspec := findCtrAux_spec _ (htGm ⟨3, by decide⟩ + 1) 0 ctr hfc
    have hctr_lt : ctr < 2 ^ htCtrBits ⟨3, by decide⟩ := by
      have := hspec.2.1; unfold htGm at this
      have hpos' := htCtrCap_pos ⟨3, by decide⟩
      have hle' := htCtrCap_le_bits ⟨3, by decide⟩
      omega
    have hctr_eq : (BitVec.ofNat (htCtrBits ⟨3, by decide⟩) ctr).toNat = ctr := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctr_lt]
    have hacc : wotsAcceptAns ⟨3, by decide⟩ (h (reqWotsDigest 3 (htLeafIdx pos ⟨3, by decide⟩) ctr
        (htTreeAddr pos ⟨3, by decide⟩) childRoot)) (htTargetF h skSeed pos ⟨3, by decide⟩) = true :=
      hspec.2.2.1
    unfold wotsAcceptAns wotsAcceptC at hacc
    have hvalid : wotsValidC ⟨3, by decide⟩
        (merkleWords (h (reqWotsDigest 3 (htLeafIdx pos ⟨3, by decide⟩) ctr (htTreeAddr pos ⟨3, by decide⟩) childRoot))).1
        (merkleWords (h (reqWotsDigest 3 (htLeafIdx pos ⟨3, by decide⟩) ctr (htTreeAddr pos ⟨3, by decide⟩) childRoot))).2 = true :=
      (Bool.and_eq_true _ _ |>.mp hacc).1
    have hpay : payloadC ⟨3, by decide⟩
        (merkleWords (h (reqWotsDigest 3 (htLeafIdx pos ⟨3, by decide⟩) ctr (htTreeAddr pos ⟨3, by decide⟩) childRoot))).1
        (merkleWords (h (reqWotsDigest 3 (htLeafIdx pos ⟨3, by decide⟩) ctr (htTreeAddr pos ⟨3, by decide⟩) childRoot))).2 =
        htTargetF h skSeed pos ⟨3, by decide⟩ :=
      decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hacc).2
    unfold verifyHtLayerTopF
    dsimp only
    rw [hctr_eq]
    have hcl : carryTarget ⟨3, by decide⟩ (if (authZero ⟨3, by decide⟩).val = 0 then carryClear ⟨3, by decide⟩
        (xmssAuthF h skSeed ⟨3, by decide⟩ (htTreeAddr pos ⟨3, by decide⟩) (htLeafIdx pos ⟨3, by decide⟩) (authZero ⟨3, by decide⟩))
        else xmssAuthF h skSeed ⟨3, by decide⟩ (htTreeAddr pos ⟨3, by decide⟩) (htLeafIdx pos ⟨3, by decide⟩) (authZero ⟨3, by decide⟩)) = 0 := by
      have hz : (authZero ⟨3, by decide⟩).val = 0 := rfl
      rw [if_pos hz]; exact carryTarget_carryClear ⟨3, by decide⟩ _
    rw [if_neg (by rw [hcl]; exact not_not.mpr rfl)]
    rw [if_neg (by rw [hvalid]; decide)]
    have hauth : ∀ w c, splicedAuth ⟨3, by decide⟩
        { wots := w, auth := fun k => if k.val = 0 then carryClear ⟨3, by decide⟩
            (xmssAuthF h skSeed ⟨3, by decide⟩ (htTreeAddr pos ⟨3, by decide⟩)
              (htLeafIdx pos ⟨3, by decide⟩) k)
          else xmssAuthF h skSeed ⟨3, by decide⟩ (htTreeAddr pos ⟨3, by decide⟩)
              (htLeafIdx pos ⟨3, by decide⟩) k, ctr := c }
        (payloadC ⟨3, by decide⟩ (merkleWords (h (reqWotsDigest 3 (htLeafIdx pos ⟨3, by decide⟩) ctr
          (htTreeAddr pos ⟨3, by decide⟩) childRoot))).1
          (merkleWords (h (reqWotsDigest 3 (htLeafIdx pos ⟨3, by decide⟩) ctr
          (htTreeAddr pos ⟨3, by decide⟩) childRoot))).2) =
        xmssAuthF h skSeed ⟨3, by decide⟩ (htTreeAddr pos ⟨3, by decide⟩) (htLeafIdx pos ⟨3, by decide⟩) := by
      intro w c
      funext k
      unfold splicedAuth; dsimp only
      by_cases hk0 : k.val = 0
      · have hkz : k = authZero ⟨3, by decide⟩ := Fin.ext hk0
        rw [if_pos hk0, if_pos hk0, hpay, hkz]
        exact carrySplice_carryClear ⟨3, by decide⟩ _
      · rw [if_neg hk0, if_neg hk0]
    rw [hauth]
    have hends :
        (fun c : Fin (htL ⟨3, by decide⟩) =>
          let w := merkleWords (h (reqWotsDigest 3 (htLeafIdx pos ⟨3, by decide⟩) ctr (htTreeAddr pos ⟨3, by decide⟩) childRoot))
          let d := extractDigitC ⟨3, by decide⟩ w.1 w.2 c
          wotsChainF h ⟨3, by decide⟩ (htLeafIdx pos ⟨3, by decide⟩) c.val (htTreeAddr pos ⟨3, by decide⟩) d
            (wotsChainF h ⟨3, by decide⟩ (htLeafIdx pos ⟨3, by decide⟩) c.val (htTreeAddr pos ⟨3, by decide⟩) 0
              (loNodeC (h (reqPrfWots 3 (htLeafIdx pos ⟨3, by decide⟩) c.val (htTreeAddr pos ⟨3, by decide⟩) skSeed))) d)
            (htW ⟨3, by decide⟩ - 1 - d)) =
        (fun c : Fin (htL ⟨3, by decide⟩) =>
          wotsChainF h ⟨3, by decide⟩ (htLeafIdx pos ⟨3, by decide⟩) c.val (htTreeAddr pos ⟨3, by decide⟩) 0
            (loNodeC (h (reqPrfWots 3 (htLeafIdx pos ⟨3, by decide⟩) c.val (htTreeAddr pos ⟨3, by decide⟩) skSeed)))
            (htW ⟨3, by decide⟩ - 1)) := by
      funext c; dsimp only
      set w := merkleWords (h (reqWotsDigest 3 (htLeafIdx pos ⟨3, by decide⟩) ctr (htTreeAddr pos ⟨3, by decide⟩) childRoot))
      set d := extractDigitC ⟨3, by decide⟩ w.1 w.2 c
      have hdlt : d ≤ htW ⟨3, by decide⟩ - 1 := extractDigitC_le_max ⟨3, by decide⟩ w.1 w.2 hvalid c
      have hadd := wotsChainF_add h ⟨3, by decide⟩ (htLeafIdx pos ⟨3, by decide⟩) c.val (htTreeAddr pos ⟨3, by decide⟩) 0
        (loNodeC (h (reqPrfWots 3 (htLeafIdx pos ⟨3, by decide⟩) c.val (htTreeAddr pos ⟨3, by decide⟩) skSeed)))
        d (htW ⟨3, by decide⟩ - 1 - d)
      rw [Nat.zero_add, Nat.add_sub_cancel' hdlt] at hadd
      exact hadd
    rw [hends]
    apply congrArg some
    have hleaf_eq :
        loNodeM (h (reqWotsCompress (htL ⟨3, by decide⟩) (htL_le_23 ⟨3, by decide⟩) 3
          (htLeafIdx pos ⟨3, by decide⟩) (htTreeAddr pos ⟨3, by decide⟩)
          (fun c => wotsChainF h ⟨3, by decide⟩ (htLeafIdx pos ⟨3, by decide⟩) c.val
            (htTreeAddr pos ⟨3, by decide⟩) 0
            (loNodeC (h (reqPrfWots 3 (htLeafIdx pos ⟨3, by decide⟩) c.val (htTreeAddr pos ⟨3, by decide⟩) skSeed)))
            (htW ⟨3, by decide⟩ - 1)))) =
        wotsLeafF h skSeed ⟨3, by decide⟩ (htTreeAddr pos ⟨3, by decide⟩) (htLeafIdx pos ⟨3, by decide⟩) := rfl
    rw [hleaf_eq, xmssClimbMF_eq]
    have hlf0 : htLeafIdx pos ⟨3, by decide⟩ / 2 ^ 8 = 0 := by
      unfold htLeafIdx htH
      exact Nat.div_eq_of_lt (Nat.mod_lt _ (by decide))
    rw [htTreeAddr_top_zero pos hpos, hlf0]

/-! ### Radix-155 validity of honest signature nodes

Every node of an honest signature is the image of `loNodeC` / `loNodeM` (possibly with low bits cleared), so
it is valid once the node maps are. The two map facts are taken as explicit hypotheses named
`loNodeC_valid` / `loNodeM_valid` (to be discharged by the node-map lemmas of the same names). -/

theorem bgsGuardChainF_valid (loNodeC_valid : ∀ x, ValidC (loNodeC x)) (h : Hash) (ri ow lf : Nat)
    (tIdx : BitVec 64) (start : Nat) (node : NodeC) (steps : Nat) (hn : ValidC node) :
    ValidC (bgsGuardChainF h ri ow lf tIdx start node steps) := by
  induction steps generalizing start node with
  | zero => exact hn
  | succ k ih => exact ih _ _ (loNodeC_valid _)

theorem bgsEdgeChainF_valid (loNodeC_valid : ∀ x, ValidC (loNodeC x)) (h : Hash) (ri ow d idx : Nat)
    (tIdx : BitVec 64) (start : Nat) (node : NodeC) (steps : Nat) (hn : ValidC node) :
    ValidC (bgsEdgeChainF h ri ow d idx tIdx start node steps) := by
  induction steps generalizing start node with
  | zero => exact hn
  | succ k ih => exact ih _ _ (loNodeC_valid _)

theorem wotsChainF_valid (loNodeC_valid : ∀ x, ValidC (loNodeC x)) (h : Hash) (layer : Fin 4)
    (lf ch : Nat) (ta : BitVec 64) (start : Nat) (node : NodeC) (steps : Nat) (hn : ValidC node) :
    ValidC (wotsChainF h layer lf ch ta start node steps) := by
  induction steps generalizing start node with
  | zero => exact hn
  | succ k ih => exact ih _ _ (loNodeC_valid _)

theorem bgsSubtreeF_valid (loNodeC_valid : ∀ x, ValidC (loNodeC x)) (h : Hash) (skSeed : Node)
    (tIdx : BitVec 64) (ri ow : Nat) (nextRoot : Nat → NodeC) (k p : Nat) :
    ValidC (bgsSubtreeF h skSeed tIdx ri ow nextRoot k p) := by
  cases k <;> (unfold bgsSubtreeF; exact loNodeC_valid _)

theorem bgsTopNodeM_valid (loNodeM_valid : ∀ x, ValidM (loNodeM x)) (h : Hash) (skSeed : Node)
    (tIdx : BitVec 64) (k p : Nat) : ValidM (bgsTopNodeM h skSeed tIdx k p) := by
  cases k <;> (unfold bgsTopNodeM; exact loNodeM_valid _)

theorem xmssNodeMF_valid (loNodeM_valid : ∀ x, ValidM (loNodeM x)) (h : Hash) (skSeed : Node)
    (layer : Fin 4) (ta : BitVec 64) (k p : Nat) : ValidM (xmssNodeMF h skSeed layer ta k p) := by
  cases k <;> (unfold xmssNodeMF; exact loNodeM_valid _)

theorem bgsSignRoundGL4F_valid (loNodeC_valid : ∀ x, ValidC (loNodeC x)) (h : Hash) (skSeed : Node)
    (tIdx : BitVec 64) (ri ow lf : Nat) (digs : Fin 4 → Nat) (nextRoot : Nat → NodeC) (d : Fin 4) :
    ValidC (bgsSignRoundGL4F h skSeed tIdx ri ow lf digs nextRoot d) := by
  unfold bgsSignRoundGL4F
  exact bgsEdgeChainF_valid loNodeC_valid _ _ _ _ _ _ _ _ _ (bgsSubtreeF_valid loNodeC_valid _ _ _ _ _ _ _ _)

theorem bgsSignRoundG4F_valid (loNodeC_valid : ∀ x, ValidC (loNodeC x)) (h : Hash) (skSeed : Node)
    (tIdx : BitVec 64) (ow lf : Nat) (digs : Fin 5 → Nat) (nextRoot : Nat → NodeC) :
    ValidC (bgsSignRoundG4F h skSeed tIdx ow lf digs nextRoot).guard ∧
      ∀ d, ValidC ((bgsSignRoundG4F h skSeed tIdx ow lf digs nextRoot).edges d) := by
  unfold bgsSignRoundG4F
  exact ⟨bgsGuardChainF_valid loNodeC_valid _ _ _ _ _ _ _ _ (loNodeC_valid _), fun d =>
    bgsEdgeChainF_valid loNodeC_valid _ _ _ _ _ _ _ _ _ (bgsSubtreeF_valid loNodeC_valid _ _ _ _ _ _ _ _)⟩

theorem bgsSignRoundG3F_valid (loNodeC_valid : ∀ x, ValidC (loNodeC x)) (h : Hash) (skSeed : Node)
    (tIdx : BitVec 64) (ow lf : Nat) (digs : Fin 4 → Nat) :
    ValidC (bgsSignRoundG3F h skSeed tIdx ow lf digs).guard ∧
      ∀ d, ValidC ((bgsSignRoundG3F h skSeed tIdx ow lf digs).edges d) := by
  unfold bgsSignRoundG3F
  exact ⟨bgsGuardChainF_valid loNodeC_valid _ _ _ _ _ _ _ _ (loNodeC_valid _), fun d =>
    bgsEdgeChainF_valid loNodeC_valid _ _ _ _ _ _ _ _ _ (bgsSubtreeF_valid loNodeC_valid _ _ _ _ _ _ _ _)⟩

private theorem signHtLayerF_valid (loNodeC_valid : ∀ x, ValidC (loNodeC x))
    (loNodeM_valid : ∀ x, ValidM (loNodeM x)) (h : Hash) (skSeed : Node) (pos : Nat) (layer : Fin 4)
    (childRoot : BitVec 256) (ls : HtLayerSig layer) (r : BitVec 256)
    (hs : signHtLayerF h skSeed pos layer childRoot = some (ls, r)) :
    (∀ c, ValidC (ls.wots c)) ∧ ∀ k, ValidM (ls.auth k) := by
  unfold signHtLayerF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  cases hfc : findWotsCtrF h layer (htLeafIdx pos layer) (htTreeAddr pos layer) childRoot
      (htTargetF h skSeed pos layer) with
  | none => rw [hfc] at hs; simp at hs
  | some ctr =>
    rw [hfc] at hs; injection hs with hp
    have hls : ls = _ := (Prod.mk.inj hp).1.symm
    subst hls
    refine ⟨fun c => wotsChainF_valid loNodeC_valid _ _ _ _ _ _ _ _ (loNodeC_valid _), fun k => ?_⟩
    dsimp only
    split
    · exact xmssNodeMF_valid loNodeM_valid _ _ _ _ _ _
    · exact xmssNodeMF_valid loNodeM_valid _ _ _ _ _ _

private theorem gcClearTop_valid (ls : HtLayerSig ⟨3, by decide⟩) (hv : ∀ k, ValidM (ls.auth k)) :
    ∀ k, ValidM ((gcClearTop ls).auth k) := by
  intro k
  unfold gcClearTop; dsimp only
  split
  · exact hv k
  · exact hv k

/-- Every honest signature returned by `signStructF` has `validTail = true`, `CarryCleared`, `CtrInBounds`,
`GcCleared`, and (given the node-map validity facts) `NodesValid`. -/
theorem signStructF_wellFormed (loNodeC_valid : ∀ x, ValidC (loNodeC x))
    (loNodeM_valid : ∀ x, ValidM (loNodeM x)) (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : signStructF h sk msg = some sig) :
    sig.validTail = true ∧ CarryCleared sig ∧ CtrInBounds sig ∧ GcCleared sig ∧ NodesValid sig := by
  unfold signStructF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  cases hfc : findFtsCtrF h _ _ msg with
  | none => rw [hfc] at hs; simp at hs
  | some walkIdx =>
    rw [hfc] at hs; dsimp only at hs
    cases h0 : signHtLayerF h _ _ ⟨0, by decide⟩ _ with
    | none => rw [h0] at hs; simp at hs
    | some p0 =>
      rcases p0 with ⟨ls0, r0⟩; rw [h0] at hs; dsimp only at hs
      cases h1 : signHtLayerF h _ _ ⟨1, by decide⟩ _ with
      | none => rw [h1] at hs; simp at hs
      | some p1 =>
        rcases p1 with ⟨ls1, r1⟩; rw [h1] at hs; dsimp only at hs
        cases h2 : signHtLayerF h _ _ ⟨2, by decide⟩ _ with
        | none => rw [h2] at hs; simp at hs
        | some p2 =>
          rcases p2 with ⟨ls2, r2⟩; rw [h2] at hs; dsimp only at hs
          cases h3 : signHtLayerF h _ _ ⟨3, by decide⟩ _ with
          | none => rw [h3] at hs; simp at hs
          | some p3 =>
            rcases p3 with ⟨ls3, r3⟩; rw [h3] at hs; dsimp only at hs
            injection hs with hsig; subst hsig
            refine ⟨rfl, fun l => ?_, fun l => ?_, gcTarget_gcClear _, ?_⟩
            rotate_left 2
            · have v0 := signHtLayerF_valid loNodeC_valid loNodeM_valid _ _ _ ⟨0, by decide⟩ _ ls0 r0 h0
              have v1 := signHtLayerF_valid loNodeC_valid loNodeM_valid _ _ _ ⟨1, by decide⟩ _ ls1 r1 h1
              have v2 := signHtLayerF_valid loNodeC_valid loNodeM_valid _ _ _ ⟨2, by decide⟩ _ ls2 r2 h2
              have v3 := signHtLayerF_valid loNodeC_valid loNodeM_valid _ _ _ ⟨3, by decide⟩ _ ls3 r3 h3
              have hC := loNodeC_valid
              refine ⟨bgsSubtreeF_valid hC _ _ _ _ _ _ _ _, fun k => bgsTopNodeM_valid loNodeM_valid _ _ _ _ _,
                fun d => bgsSignRoundGL4F_valid hC _ _ _ _ _ _ _ _ _,
                fun r d => bgsSignRoundGL4F_valid hC _ _ _ _ _ _ _ _ _,
                (bgsSignRoundG4F_valid hC _ _ _ _ _ _ _).1, (bgsSignRoundG4F_valid hC _ _ _ _ _ _ _).2,
                fun r d => bgsSignRoundGL4F_valid hC _ _ _ _ _ _ _ _ _,
                (bgsSignRoundG3F_valid hC _ _ _ _ _ _).1, (bgsSignRoundG3F_valid hC _ _ _ _ _ _).2,
                fun l => ?_⟩
              fin_cases l
              · exact v0
              · exact v1
              · exact v2
              · exact ⟨v3.1, gcClearTop_valid ls3 v3.2⟩
            · fin_cases l
              · exact (signHtLayerF_cleared _ _ _ ⟨0, by decide⟩ _ ls0 r0 h0).1
              · exact (signHtLayerF_cleared _ _ _ ⟨1, by decide⟩ _ ls1 r1 h1).1
              · exact (signHtLayerF_cleared _ _ _ ⟨2, by decide⟩ _ ls2 r2 h2).1
              · exact (signHtLayerF_cleared _ _ _ ⟨3, by decide⟩ _ ls3 r3 h3).1
            · fin_cases l
              · exact (signHtLayerF_cleared _ _ _ ⟨0, by decide⟩ _ ls0 r0 h0).2
              · exact (signHtLayerF_cleared _ _ _ ⟨1, by decide⟩ _ ls1 r1 h1).2
              · exact (signHtLayerF_cleared _ _ _ ⟨2, by decide⟩ _ ls2 r2 h2).2
              · exact (signHtLayerF_cleared _ _ _ ⟨3, by decide⟩ _ ls3 r3 h3).2

/-- Deterministic correctness of `F5_2871`: whenever `signStructF` succeeds, `verifyStructF` accepts! -/
theorem verify_sign_eq_true (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : signStructF h sk msg = some sig) :
    verifyStructF h (keygenF h sk) msg sig = true := by
  unfold signStructF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  set skSeed := skSeedOf sk
  set skPrf := skPrfOf sk
  set baseSalt := saltOf (h (reqPrfMsg skPrf msg))
  cases hfc : findFtsCtrF h (gcTgtF h skSeed) baseSalt msg with
  | none => rw [hfc] at hs; simp at hs
  | some walkIdx =>
    rw [hfc] at hs; dsimp only at hs
    have hfts_spec := findCtrAux_spec _ (FTS_MAX_CTR + 1) 0 walkIdx hfc
    have hacc_T : hmsgAcceptT (gcTgtF h skSeed) (h (reqHMsgFolded (foldSalt baseSalt walkIdx) msg)) = true :=
      hfts_spec.2.2.1
    have hacc_hmsg := ((hmsgAcceptT_iff _ _).mp hacc_T).1
    have hc16 := ((hmsgAcceptT_iff _ _).mp hacc_T).2
    set salt := foldSalt baseSalt walkIdx
    set dec := decodeHMsg (h (reqHMsgFolded salt msg))
    set tIdx := BitVec.ofNat 64 dec.pos.val
    set rBgs := bgsRoot256F h skSeed tIdx
    cases h0 : signHtLayerF h skSeed dec.pos.val ⟨0, by decide⟩ rBgs with
    | none => rw [h0] at hs; simp at hs
    | some p0 =>
      rcases p0 with ⟨ls0, r0⟩; rw [h0] at hs; dsimp only at hs
      cases h1 : signHtLayerF h skSeed dec.pos.val ⟨1, by decide⟩ r0 with
      | none => rw [h1] at hs; simp at hs
      | some p1 =>
        rcases p1 with ⟨ls1, r1⟩; rw [h1] at hs; dsimp only at hs
        cases h2 : signHtLayerF h skSeed dec.pos.val ⟨2, by decide⟩ r1 with
        | none => rw [h2] at hs; simp at hs
        | some p2 =>
          rcases p2 with ⟨ls2, r2⟩; rw [h2] at hs; dsimp only at hs
          cases h3 : signHtLayerF h skSeed dec.pos.val ⟨3, by decide⟩ r2 with
          | none => rw [h3] at hs; simp at hs
          | some p3 =>
            rcases p3 with ⟨ls3, r3⟩; rw [h3] at hs; dsimp only at hs
            injection hs with hsig; subst hsig
            unfold verifyStructF
            dsimp only
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hacc_hmsg]
            have hbgs : bgsVerifyF h dec
                (bgsSignUPath0F h skSeed tIdx dec.uInit.val)
                (bgsSignUPathF h skSeed tIdx dec.uInit.val)
                (bgsSignRoundGL4F h skSeed tIdx 0 dec.uInit.val (dec.edges11 ⟨0, by decide⟩).val
                  (r0Digit dec.rk0) (fun lf => bgsRoundRootC h skSeed tIdx 10 ((dec.uInit.val % 16) * 16 + lf)))
                (fun r =>
                  let ri := r.val + 1
                  let ow := (bgsOwner dec ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
                  let lf := (dec.edges11 ⟨ri, by omega⟩).val
                  let nextFn : Nat → NodeC := fun x => bgsRoundRootC h skSeed tIdx (9 - r.val) ((ow % 16) * 16 + x)
                  bgsSignRoundGL4F h skSeed tIdx ri ow lf (rglDigit (dec.rkGL ⟨r.val, by omega⟩)) nextFn)
                (bgsSignRoundG4F h skSeed tIdx (bgsOwner dec ⟨5, by decide⟩).addr
                  (dec.edges11 ⟨5, by decide⟩).val (rgDigit dec.rkG5)
                  (fun x => bgsRoundRootC h skSeed tIdx 5 (((bgsOwner dec ⟨5, by decide⟩).addr % 16) * 16 + x)))
                (fun r =>
                  let ri := r.val + 6
                  let ow := (bgsOwner dec ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
                  let lf := (dec.edges11 ⟨ri, by omega⟩).val
                  let nextFn : Nat → NodeC := fun x => bgsRoundRootC h skSeed tIdx (4 - r.val) ((ow % 16) * 16 + x)
                  bgsSignRoundGL4F h skSeed tIdx ri ow lf (rglDigit (dec.rkGL ⟨4 + r.val, by omega⟩)) nextFn)
                (bgsSignRoundG3F h skSeed tIdx (bgsOwner dec ⟨11, by decide⟩).addr dec.edge11.val (rlDigit dec.rkL)) =
                rBgs := by
              unfold bgsVerifyF
              have hr11 : bgsClimbG3C h tIdx (bgsOwner dec ⟨11, by decide⟩).addr dec.edge11.val (rlDigit dec.rkL)
                  (bgsSignRoundG3F h skSeed tIdx (bgsOwner dec ⟨11, by decide⟩).addr dec.edge11.val (rlDigit dec.rkL)) =
                  bgsRoundRootC h skSeed tIdx 0 (bgsOwner dec ⟨11, by decide⟩).addr :=
                bgsSubtreeF_climbG3 h skSeed tIdx _ _ dec.edge11.isLt _ (fun j => by
                  have := rlDigit_le dec.rkL j
                  fin_cases j <;> simpa [capListL, rlCaps] using this)
              have hstepLo (r : Fin 5) :
                  let ri := r.val + 6
                  let ow := (bgsOwner dec ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
                  let lf := (dec.edges11 ⟨ri, by omega⟩).val
                  let nextFn : Nat → NodeC := fun x => bgsRoundRootC h skSeed tIdx (4 - r.val) ((ow % 16) * 16 + x)
                  bgsClimbGL4C h tIdx ri ow lf (rglDigit (dec.rkGL ⟨4 + r.val, by omega⟩))
                    (bgsSignRoundGL4F h skSeed tIdx ri ow lf (rglDigit (dec.rkGL ⟨4 + r.val, by omega⟩)) nextFn)
                    (bgsRoundRootC h skSeed tIdx (4 - r.val) (bgsOwner dec ⟨ri + 1, by unfold BGS_ROUNDS; omega⟩).addr) =
                  bgsRoundRootC h skSeed tIdx (5 - r.val) ow := by
                dsimp only
                have hsh : (bgsOwner dec ⟨r.val + 7, by unfold BGS_ROUNDS; omega⟩).addr =
                    ((bgsOwner dec ⟨r.val + 6, by unfold BGS_ROUNDS; omega⟩).addr % 16) * 16 +
                      (dec.edges11 ⟨r.val + 6, by omega⟩).val := by
                  rw [bgsOwner_succ dec ⟨r.val + 6, by omega⟩, Owner.shift_addr]
                rw [hsh]
                have hcl := bgsSubtreeF_climbGL4 h skSeed tIdx (r.val + 6)
                  (bgsOwner dec ⟨r.val + 6, by unfold BGS_ROUNDS; omega⟩).addr
                  (dec.edges11 ⟨r.val + 6, by omega⟩).val (by omega) (by omega)
                  (dec.edges11 ⟨r.val + 6, by omega⟩).isLt (rglDigit (dec.rkGL ⟨4 + r.val, by omega⟩))
                  (fun j => by
                    have := rglDigit_le (dec.rkGL ⟨4 + r.val, by omega⟩) j
                    unfold rowCap
                    simp only [show r.val + 6 ≠ 0 by omega, show r.val + 6 ≠ 5 by omega,
                      show r.val + 6 ≠ 11 by omega, ↓reduceIte]
                    fin_cases j <;> simpa [capListGL, rglCaps] using this)
                  (fun x => bgsRoundRootC h skSeed tIdx (4 - r.val)
                    (((bgsOwner dec ⟨r.val + 6, by unfold BGS_ROUNDS; omega⟩).addr % 16) * 16 + x))
                rw [hcl]
                have h5 : 5 - r.val = (4 - r.val) + 1 := by omega
                rw [h5]; conv_rhs => unfold bgsRoundRootC
                have h11 : 11 - ((4 - r.val) + 1) = r.val + 6 := by omega
                simp only [h11]
              have hr5 : bgsClimbG4C h tIdx (bgsOwner dec ⟨5, by decide⟩).addr
                  (dec.edges11 ⟨5, by decide⟩).val (rgDigit dec.rkG5)
                  (bgsSignRoundG4F h skSeed tIdx (bgsOwner dec ⟨5, by decide⟩).addr
                    (dec.edges11 ⟨5, by decide⟩).val (rgDigit dec.rkG5)
                    (fun x => bgsRoundRootC h skSeed tIdx 5 (((bgsOwner dec ⟨5, by decide⟩).addr % 16) * 16 + x)))
                  (bgsRoundRootC h skSeed tIdx 5 (bgsOwner dec ⟨6, by decide⟩).addr) =
                  bgsRoundRootC h skSeed tIdx 6 (bgsOwner dec ⟨5, by decide⟩).addr := by
                have hsh : (bgsOwner dec ⟨6, by decide⟩).addr =
                    ((bgsOwner dec ⟨5, by decide⟩).addr % 16) * 16 + (dec.edges11 ⟨5, by decide⟩).val := by
                  rw [bgsOwner_succ dec ⟨5, by decide⟩, Owner.shift_addr]
                rw [hsh]
                have hcl := bgsSubtreeF_climbG4 h skSeed tIdx (bgsOwner dec ⟨5, by decide⟩).addr
                  (dec.edges11 ⟨5, by decide⟩).val (dec.edges11 ⟨5, by decide⟩).isLt (rgDigit dec.rkG5)
                  (fun j => by
                    have := rgDigit_le dec.rkG5 j
                    fin_cases j <;> simpa [capListG, rgCaps] using this)
                  (fun x => bgsRoundRootC h skSeed tIdx 5 (((bgsOwner dec ⟨5, by decide⟩).addr % 16) * 16 + x))
                rw [hcl]; rfl
              have hstepHi (r : Fin 4) :
                  let ri := r.val + 1
                  let ow := (bgsOwner dec ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
                  let lf := (dec.edges11 ⟨ri, by omega⟩).val
                  let nextFn : Nat → NodeC := fun x => bgsRoundRootC h skSeed tIdx (9 - r.val) ((ow % 16) * 16 + x)
                  bgsClimbGL4C h tIdx ri ow lf (rglDigit (dec.rkGL ⟨r.val, by omega⟩))
                    (bgsSignRoundGL4F h skSeed tIdx ri ow lf (rglDigit (dec.rkGL ⟨r.val, by omega⟩)) nextFn)
                    (bgsRoundRootC h skSeed tIdx (9 - r.val) (bgsOwner dec ⟨ri + 1, by unfold BGS_ROUNDS; omega⟩).addr) =
                  bgsRoundRootC h skSeed tIdx (10 - r.val) ow := by
                dsimp only
                have hsh : (bgsOwner dec ⟨r.val + 2, by unfold BGS_ROUNDS; omega⟩).addr =
                    ((bgsOwner dec ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩).addr % 16) * 16 +
                      (dec.edges11 ⟨r.val + 1, by omega⟩).val := by
                  rw [bgsOwner_succ dec ⟨r.val + 1, by omega⟩, Owner.shift_addr]
                rw [hsh]
                have hcl := bgsSubtreeF_climbGL4 h skSeed tIdx (r.val + 1)
                  (bgsOwner dec ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩).addr
                  (dec.edges11 ⟨r.val + 1, by omega⟩).val (by omega) (by omega)
                  (dec.edges11 ⟨r.val + 1, by omega⟩).isLt (rglDigit (dec.rkGL ⟨r.val, by omega⟩))
                  (fun j => by
                    have := rglDigit_le (dec.rkGL ⟨r.val, by omega⟩) j
                    unfold rowCap
                    simp only [show r.val + 1 ≠ 0 by omega, show r.val + 1 ≠ 5 by omega,
                      show r.val + 1 ≠ 11 by omega, ↓reduceIte]
                    fin_cases j <;> simpa [capListGL, rglCaps] using this)
                  (fun x => bgsRoundRootC h skSeed tIdx (9 - r.val)
                    (((bgsOwner dec ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩).addr % 16) * 16 + x))
                rw [hcl]
                have h10 : 10 - r.val = (9 - r.val) + 1 := by omega
                rw [h10]; conv_rhs => unfold bgsRoundRootC
                have h11 : 11 - ((9 - r.val) + 1) = r.val + 1 := by omega
                simp only [h11]
              have hr10 := hstepLo ⟨4, by decide⟩
              have hr9  := hstepLo ⟨3, by decide⟩
              have hr8  := hstepLo ⟨2, by decide⟩
              have hr7  := hstepLo ⟨1, by decide⟩
              have hr6  := hstepLo ⟨0, by decide⟩
              have hr4  := hstepHi ⟨3, by decide⟩
              have hr3  := hstepHi ⟨2, by decide⟩
              have hr2  := hstepHi ⟨1, by decide⟩
              have hr1  := hstepHi ⟨0, by decide⟩
              dsimp only at hr10 hr9 hr8 hr7 hr6 hr4 hr3 hr2 hr1 ⊢
              rw [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]
              have hsh0 : (bgsOwner dec ⟨1, by decide⟩).addr =
                  (dec.uInit.val % 16) * 16 + (dec.edges11 ⟨0, by decide⟩).val := by
                rw [bgsOwner_succ dec ⟨0, by decide⟩, bgsOwner_zero, Owner.shift_addr, initOwner_addr]
              rw [hsh0]
              have hr0 := bgsSubtreeF_climbGL4 h skSeed tIdx 0 dec.uInit.val (dec.edges11 ⟨0, by decide⟩).val
                (by decide) (by decide)
                (dec.edges11 ⟨0, by decide⟩).isLt (r0Digit dec.rk0) (fun j => by
                  have := r0Digit_le dec.rk0 j
                  fin_cases j <;> simpa [rowCap, capList0, r0Caps] using this)
                (fun lf => bgsRoundRootC h skSeed tIdx 10 ((dec.uInit.val % 16) * 16 + lf))
              rw [hr0]
              exact bgsVerifyTopClimbF_eq h skSeed tIdx dec.uInit.val dec.uInit.isLt
            rw [hbgs]
            rw [verifyHtLayer256F_sign h skSeed dec.pos.val ⟨0, by decide⟩ rBgs ls0 r0 h0]; dsimp only
            rw [verifyHtLayer256F_sign h skSeed dec.pos.val ⟨1, by decide⟩ r0 ls1 r1 h1]; dsimp only
            rw [verifyHtLayer256F_sign h skSeed dec.pos.val ⟨2, by decide⟩ r1 ls2 r2 h2]; dsimp only
            have hc16' : hmsgC16 (h (reqHMsgFolded salt msg)) = gcTarget (ls3.auth gcIdx) := by
              rw [hc16, Nat.mod_eq_of_lt (gcTgtF_lt _ _ _), gcTgtF_eq_auth _ _ _ dec.pos.isLt]
              rw [signHtLayerF_auth h skSeed dec.pos.val ⟨3, by decide⟩ r2 ls3 r3 h3 gcIdx (by decide)]
            rw [hc16', gcSpliceTop_gcClearTop]
            rw [verifyHtLayerTopF_sign h skSeed dec.pos.val dec.pos.isLt r2 ls3 r3 h3]; dsimp only
            simp [keygenF, skSeed]

theorem verifyWireF_signWireF [WireCodec] (loNodeC_valid : ∀ x, ValidC (loNodeC x))
    (loNodeM_valid : ∀ x, ValidM (loNodeM x)) (h : Hash) (sk : SecretKey) (msg : Message)
    (raw : Bytes SIG_BYTES) (hs : signWireF h sk msg = some raw) :
    verifyWireF h (keygenF h sk) msg raw = true := by
  unfold signWireF at hs
  cases hss : signStructF h sk msg with
  | none => rw [hss] at hs; simp at hs
  | some sig =>
    rw [hss] at hs; simp only [Option.map_some, Option.some.injEq] at hs
    subst hs
    obtain ⟨hv, hcl, hctr, hgc, hnv⟩ := signStructF_wellFormed loNodeC_valid loNodeM_valid h sk msg sig hss
    unfold verifyWireF
    rw [WireCodec.decode_encode sig hv hcl hctr hgc hnv]

    exact verify_sign_eq_true h sk msg sig hss

/-! ### Exact Deterministic Compression Constants & Query Call Counters -/

/-- Exact Layer-3 keygen compression count: `256 * (20 * 69 + 6) + 255 = 355,071 ≤ 395,263`. -/
abbrev KEYGEN_COMPS : Nat := 355071

/-- Exact Layer-3 keygen hash call count: `256 * (20 * 69 + 1) + 255 = 353,791`. -/
abbrev KEYGEN_CALLS : Nat := 353791

/-- Exact universal verification compression count: `1 + 445 + 434 + 433 + 484 + 541 = 2,338`
    (target sums 507, 508, 624, 834). -/
abbrev VERIFY_COMPS : Nat := 2338

/-- Top-table compressions, built once before the salt walk: the 256 layer-3 leaves and their 255
merges, `256 * (20 * 69 + 6) + 255 = 355,071`. -/
abbrev TABLE_COMPS : Nat := 355071

/-- Layer-3 signing from the table: the target leaf re-derived with its revealed chain values
(`20 * 69 + 6 = 1,386`). -/
abbrev L3_SIGN_COMPS : Nat := 1386

/-- Exact deterministic signing compression count:
    `1 (PRF_MSG) + 355,071 (top table) + 580,991 (FTS) + 2,525,181 (HT layers 0..2) + 1,386 (layer 3)
    = 3,462,630`. -/
abbrev SIGN_DET_COMPS : Nat := 3462630

theorem keygen_comps_le_budget : KEYGEN_COMPS ≤ BUDGET_KEYGEN := by decide
theorem verify_comps_le_budget :
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * VERIFY_COMPS ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * SIG_BYTES := by decide

/-- Exact probabilistic upper bound on signing compressions (deterministic base + search trials). -/
def signCompBoundF (h : Hash) (sk : SecretKey) (msg : Message) : Nat :=
  let skSeed := skSeedOf sk
  let baseSalt := saltOf (h (reqPrfMsg (skPrfOf sk) msg))
  let ftsSteps := findCtrSteps (fun i => hmsgAcceptT (gcTgtF h skSeed)
    (h (reqHMsgFolded (foldSalt baseSalt i) msg))) (FTS_MAX_CTR + 1) 0
  match findFtsCtrF h (gcTgtF h skSeed) baseSalt msg with
  | none => 1 + TABLE_COMPS + ftsSteps
  | some walkIdx =>
    let d := decodeHMsg (h (reqHMsgFolded (foldSalt baseSalt walkIdx) msg))
    let pos := d.pos.val
    let rBgs := bgsRoot256F h skSeed (BitVec.ofNat 64 pos)
    let r0 := xmssRoot256F h skSeed ⟨0, by decide⟩ (htTreeAddr pos ⟨0, by decide⟩)
    let r1 := xmssRoot256F h skSeed ⟨1, by decide⟩ (htTreeAddr pos ⟨1, by decide⟩)
    let r2 := xmssRoot256F h skSeed ⟨2, by decide⟩ (htTreeAddr pos ⟨2, by decide⟩)
    let w0 := findCtrSteps (fun c => wotsAcceptAns ⟨0, by decide⟩
      (h (reqWotsDigest 0 (htLeafIdx pos ⟨0, by decide⟩) c (htTreeAddr pos ⟨0, by decide⟩) rBgs))
      (htTargetF h skSeed pos ⟨0, by decide⟩)) (htGm ⟨0, by decide⟩ + 1) 0
    let w1 := findCtrSteps (fun c => wotsAcceptAns ⟨1, by decide⟩
      (h (reqWotsDigest 1 (htLeafIdx pos ⟨1, by decide⟩) c (htTreeAddr pos ⟨1, by decide⟩) r0))
      (htTargetF h skSeed pos ⟨1, by decide⟩)) (htGm ⟨1, by decide⟩ + 1) 0
    let w2 := findCtrSteps (fun c => wotsAcceptAns ⟨2, by decide⟩
      (h (reqWotsDigest 2 (htLeafIdx pos ⟨2, by decide⟩) c (htTreeAddr pos ⟨2, by decide⟩) r1))
      (htTargetF h skSeed pos ⟨2, by decide⟩)) (htGm ⟨2, by decide⟩ + 1) 0
    let w3 := findCtrSteps (fun c => wotsAcceptAns ⟨3, by decide⟩
      (h (reqWotsDigest 3 (htLeafIdx pos ⟨3, by decide⟩) c (htTreeAddr pos ⟨3, by decide⟩) r2))
      (htTargetF h skSeed pos ⟨3, by decide⟩)) (htGm ⟨3, by decide⟩ + 1) 0
    SIGN_DET_COMPS + ftsSteps + w0 + w1 + w2 + w3

/-- Exact billed hash-call lower bound for signing (`1 + ftsSteps + wots grind steps`). -/
def signCallsF (h : Hash) (sk : SecretKey) (msg : Message) : Nat :=
  let skSeed := skSeedOf sk
  let baseSalt := saltOf (h (reqPrfMsg (skPrfOf sk) msg))
  let ftsSteps := findCtrSteps (fun i => hmsgAcceptT (gcTgtF h skSeed)
    (h (reqHMsgFolded (foldSalt baseSalt i) msg))) (FTS_MAX_CTR + 1) 0
  match findFtsCtrF h (gcTgtF h skSeed) baseSalt msg with
  | none => 1 + ftsSteps
  | some walkIdx =>
    let d := decodeHMsg (h (reqHMsgFolded (foldSalt baseSalt walkIdx) msg))
    let pos := d.pos.val
    let rBgs := bgsRoot256F h skSeed (BitVec.ofNat 64 pos)
    let t0 := htTargetF h skSeed pos ⟨0, by decide⟩
    let s0 := findCtrSteps (fun c => wotsAcceptAns ⟨0, by decide⟩
      (h (reqWotsDigest 0 (htLeafIdx pos ⟨0, by decide⟩) c (htTreeAddr pos ⟨0, by decide⟩) rBgs)) t0)
      (htGm ⟨0, by decide⟩ + 1) 0
    match findWotsCtrF h ⟨0, by decide⟩ (htLeafIdx pos ⟨0, by decide⟩) (htTreeAddr pos ⟨0, by decide⟩) rBgs t0 with
    | none => 1 + ftsSteps + s0
    | some _ =>
      let r0 := xmssRoot256F h skSeed ⟨0, by decide⟩ (htTreeAddr pos ⟨0, by decide⟩)
      let t1 := htTargetF h skSeed pos ⟨1, by decide⟩
      let s1 := findCtrSteps (fun c => wotsAcceptAns ⟨1, by decide⟩
        (h (reqWotsDigest 1 (htLeafIdx pos ⟨1, by decide⟩) c (htTreeAddr pos ⟨1, by decide⟩) r0)) t1)
        (htGm ⟨1, by decide⟩ + 1) 0
      match findWotsCtrF h ⟨1, by decide⟩ (htLeafIdx pos ⟨1, by decide⟩) (htTreeAddr pos ⟨1, by decide⟩) r0 t1 with
      | none => 1 + ftsSteps + s0 + s1
      | some _ =>
        let r1 := xmssRoot256F h skSeed ⟨1, by decide⟩ (htTreeAddr pos ⟨1, by decide⟩)
        let t2 := htTargetF h skSeed pos ⟨2, by decide⟩
        let s2 := findCtrSteps (fun c => wotsAcceptAns ⟨2, by decide⟩
          (h (reqWotsDigest 2 (htLeafIdx pos ⟨2, by decide⟩) c (htTreeAddr pos ⟨2, by decide⟩) r1)) t2)
          (htGm ⟨2, by decide⟩ + 1) 0
        match findWotsCtrF h ⟨2, by decide⟩ (htLeafIdx pos ⟨2, by decide⟩) (htTreeAddr pos ⟨2, by decide⟩) r1 t2 with
        | none => 1 + ftsSteps + s0 + s1 + s2
        | some _ =>
          let r2 := xmssRoot256F h skSeed ⟨2, by decide⟩ (htTreeAddr pos ⟨2, by decide⟩)
          let t3 := htTargetF h skSeed pos ⟨3, by decide⟩
          let s3 := findCtrSteps (fun c => wotsAcceptAns ⟨3, by decide⟩
            (h (reqWotsDigest 3 (htLeafIdx pos ⟨3, by decide⟩) c (htTreeAddr pos ⟨3, by decide⟩) r2)) t3)
            (htGm ⟨3, by decide⟩ + 1) 0
          1 + ftsSteps + s0 + s1 + s2 + s3

/-- Exact billed hash-call count of `verifyStructF` (1 `H_MSG` + 445 FTS + 4 HT layers). -/
def verifyCallsF (h : Hash) (msg : Message) (s : Sig) : Nat :=
  if !s.validTail then 0
  else
    let hmsg := h (reqHMsgFolded s.salt msg)
    if !hmsgAcceptLo hmsg then 1
    else
      let dec := decodeHMsg hmsg
      let rBgs := bgsVerifyF h dec s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL
      let c0 := match verifyHtLayer256F h dec.pos.val ⟨0, by decide⟩ rBgs (s.ht ⟨0, by decide⟩) with
        | none => if carryTarget ⟨0, by decide⟩ ((s.ht ⟨0, by decide⟩).auth (authZero ⟨0, by decide⟩)) ≠ 0 then 0 else 1
        | some r0 =>
          429 + match verifyHtLayer256F h dec.pos.val ⟨1, by decide⟩ r0 (s.ht ⟨1, by decide⟩) with
          | none => if carryTarget ⟨1, by decide⟩ ((s.ht ⟨1, by decide⟩).auth (authZero ⟨1, by decide⟩)) ≠ 0 then 0 else 1
          | some r1 =>
            428 + match verifyHtLayer256F h dec.pos.val ⟨2, by decide⟩ r1 (s.ht ⟨2, by decide⟩) with
            | none => if carryTarget ⟨2, by decide⟩ ((s.ht ⟨2, by decide⟩).auth (authZero ⟨2, by decide⟩)) ≠ 0 then 0 else 1
            | some r2 =>
              479 + match verifyHtLayerTopF h dec.pos.val r2 (gcSpliceTop (s.ht ⟨3, by decide⟩) (hmsgC16 hmsg)) with

              | none => if carryTarget ⟨3, by decide⟩ ((s.ht ⟨3, by decide⟩).auth (authZero ⟨3, by decide⟩)) ≠ 0 then 0 else 1
              | some _ => 536
      446 + c0

def verifyWireCallsF [WireCodec] (h : Hash) (msg : Message) (raw : Bytes SIG_BYTES) : Nat :=
  verifyCallsF h msg (WireCodec.decodeSig raw)

/-- Total number of `HashSpec` calls made by an `OracleComp HashSpec` under fixed oracle `h`. -/
def hashCalls {α : Type} (h : Hash) (p : OracleComp HashSpec α) : Nat :=
  OracleComp.construct (fun _ => 0) (fun q _ tail => 1 + tail (h q)) p

/-- Every query on every branch of an `OracleComp HashSpec` has at most 6 compression blocks (`q.1 < 6`). -/
def AllQueriesBounded {α : Type} (p : OracleComp HashSpec α) : Prop :=
  OracleComp.construct (fun _ => True) (fun q _ tail => q.1 < 6 ∧ ∀ v, tail v) p

theorem allQueriesBounded_pure {α : Type} (x : α) : AllQueriesBounded (pure x : OracleComp HashSpec α) :=
  trivial

theorem allQueriesBounded_bind {α β : Type} {p : OracleComp HashSpec α}
    {k : α → OracleComp HashSpec β}
    (hp : AllQueriesBounded p) (hk : ∀ x, AllQueriesBounded (k x)) :
    AllQueriesBounded (p >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using hk a
  | query_bind q f ih =>
    rw [bind_assoc]
    exact ⟨hp.1, fun v => ih v (hp.2 v)⟩

end ShrincsGolfCandidate.F5_2871.Spec
