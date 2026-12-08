import ShrincsGolf
import Mathlib.Tactic.IrreducibleDef

/-!
# `S = 2,874 B` (carry1: the 2,881 B leader + four layer digits, full counters) Parameters and 129-bit Nodes

Derived from the accepted 2,881-byte leader's `Bgs4/Params.lean` (organizer repository, Apache License 2.0).
Carry1 changes: the hypertree counters are sent in full (`HT_CANDS = 1`, wire radix `htWireRadix l = htMaxCtr l`);
the top node `auth[3][8]` (Merkle slot `40`) sends only `42` raw bits and the radix-`64` quotient digit
(`MERKLE_GC_LO = 42`; its other `63` bits ride as the four layer digits, `GC_Q_BITS`); the mixed-radix block is
`1,189` bits, the raw part `21,802`, one zero pad bit: `22,992 = 8 · 2,874` bits; the verifier makes one `H_wots`
probe per layer (`VERIFY_MAX_BLOCKS = 2,352`).

Locked parameter set for `9L5` butterfly (`r=9, L=5, T=32, u=4, O0=16, Omid=128`),
caps `[5,6,7,6,5,8]`, `E = 14`, `BGS_N = 6,804`, `BGS_NP = 2,300` (`kept_2300.json`),
hypertree `(9,512,20,65,521), (9,512,20,65,521), (10,1024,22,43,402), (9,418,22,43,402)`.
-/

namespace ShrincsGolfCandidate.Bgs4

open ShrincsGolf

/-! ### Competition objects & layout -/

def S_BYTES : Nat := 2874
def C_LIMIT : Nat := 574800

def LAYOUT_SK  : Nat := 0
def LAYOUT_PK  : Nat := 32
def LAYOUT_MSG : Nat := 48
def LAYOUT_SIG : Nat := 80

def bgs4Sizes : Sizes := ⟨S_BYTES⟩
def PUB_BYTES : Nat := 2874
def pubSizes : Sizes := ⟨PUB_BYTES⟩
def bgs4Layout : Layout :=
  { message := LAYOUT_MSG, secretKey := LAYOUT_SK, publicKey := LAYOUT_PK, signature := LAYOUT_SIG }

/-! ### Hypertree & WOTS+C parameters (`d = 4, H = 37`) -/

def D_LAYERS : Nat := 4
def H_TOTAL  : Nat := 37

def htHeight : Nat → Nat
  | 0 => 9
  | 1 => 9
  | 2 => 10
  | _ => 9

def htBitOffset : Nat → Nat
  | 0 => 0
  | 1 => 9
  | 2 => 18
  | 3 => 28
  | _ => 37

def htTreeBits : Nat → Nat
  | 0 => 28
  | 1 => 19
  | 2 => 9
  | _ => 0

def htTree (l : Nat) (pos : Nat) : Nat := pos / 2 ^ (htBitOffset l + htHeight l)
def htLeaf (l : Nat) (pos : Nat) : Nat := (pos / 2 ^ htBitOffset l) % 2 ^ htHeight l

def htN : Nat → Nat
  | 0 => 512
  | 1 => 512
  | 2 => 1024
  | _ => 418

def HT_INST : Nat := 112206020608

theorem htInst_eq : HT_INST = htN 0 * htN 1 * htN 2 * htN 3 := by decide

def posInRange (pos : Nat) : Bool := (List.range 4).all fun l => decide (htLeaf l pos < htN l)
def htMerged (l : Nat) : Bool := decide (l < 3)

def htL : Nat → Nat
  | 0 => 20
  | 1 => 20
  | 2 => 22
  | _ => 22

def htW : Nat → Nat
  | 0 => 65
  | 1 => 65
  | 2 => 43
  | _ => 43

def htV : Nat → Nat
  | 0 => 521
  | 1 => 521
  | 2 => 402
  | _ => 402

def htL0 (l : Nat) : Nat := (htL l + 1) / 2
def htL1 (l : Nat) : Nat := htL l / 2
def htW0 (l : Nat) : Nat := htW l ^ htL0 l
def htW1 (l : Nat) : Nat := htW l ^ htL1 l

def WOTS_HIT_K : Nat := 474
def WOTS_HIT_E : Nat := 8

def htWotsLeafBlocks : Nat → Nat
  | 0 | 1 => 6
  | _ => 6

theorem one_le_htWotsLeafBlocks (l : Nat) : 1 ≤ htWotsLeafBlocks l := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [htWotsLeafBlocks]

theorem htWotsLeafBlocks_words (l : Nat) : 2 + 2 * htL l ≤ 8 * htWotsLeafBlocks l := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [htWotsLeafBlocks, htL]

def htRadix : Nat → Nat
  | 0 => 1208151
  | 1 => 1208151
  | 2 => 1136753
  | _ => 1136753

def htMaxCtr (l : Nat) : Nat := htRadix l

theorem htMaxCtr_le (l : Nat) : htMaxCtr l ≤ 2 ^ 23 := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp only [htMaxCtr, htRadix]; decide

theorem htMaxCtr_pos (l : Nat) : 0 < htMaxCtr l := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp only [htMaxCtr, htRadix]; decide

/-- Carry1: one candidate per layer, the counter is sent in full (`htWireRadix l = htMaxCtr l`). -/
def HT_CANDS : Nat := 1
def htWireRadix (l : Nat) : Nat := htMaxCtr l

theorem htWireRadix_eq (l : Nat) : htWireRadix l = htMaxCtr l := rfl
theorem htWireRadix_pos (l : Nat) : 0 < htWireRadix l := by rw [htWireRadix_eq]; exact htMaxCtr_pos l

theorem htWireRadix_le (l : Nat) : htWireRadix l ≤ htMaxCtr l := le_of_eq (htWireRadix_eq l)

theorem htMaxCtr_le_cands (l : Nat) : htMaxCtr l ≤ HT_CANDS * htWireRadix l := by
  rw [htWireRadix_eq]; unfold HT_CANDS; omega

theorem htCand_lt (l : Nat) {c k : Nat} (hc : c < htWireRadix l) (hk : k < HT_CANDS) :
    c + k * htWireRadix l < 2 ^ 23 := by
  have hk0 : k = 0 := by unfold HT_CANDS at hk; omega
  subst hk0
  have := htMaxCtr_le l
  rw [htWireRadix_eq] at hc
  omega

/-- A full counter fits the frame's counter field. -/
theorem htWireRadix_lt (l : Nat) {c : Nat} (hc : c < htWireRadix l) : c < 2 ^ 23 := by
  have := htMaxCtr_le l
  rw [htWireRadix_eq] at hc
  omega

def PR_BITS : Nat := 30

/-! ### BGS-CC few-time signature parameters (`9L5` butterfly) -/

def BGS_K      : Nat := 1
def BGS_L      : Nat := 5
def BGS_T      : Nat := 32
def BGS_R      : Nat := 9
def BGS_B      : Nat := 2
def BGS_U      : Nat := 4
def BGS_O      : Nat := 16
def BGS_O_MID  : Nat := 128
def BGS_E      : Nat := 14
def BGS_N      : Nat := 6804
def BGS_NP     : Nat := 2300
def BGS_NP5    : Nat := 64363430000000000
def BGS_N5     : Nat := BGS_NP5
def BGS_NP4    : Nat := 27984100000000
def BGS_N4     : Nat := BGS_NP4
def BGS_Q5     : Nat := 286
def BGS_Q4     : Nat := 659186
def BGS_Q64    : Nat := BGS_Q4
def BGS_LIM5   : Nat := 18407940980000000000
def BGS_LIM4   : Nat := 18446726942600000000
def GATE_BITS  : Nat := 40
def T_GATE     : Nat := 15460000
def BGS_NK     : Nat := BGS_NP
def BGS_GATE_B : Nat := GATE_BITS
def BGS_GATE_T : Nat := T_GATE

def FTS_CTR_BITS : Nat := 25
def CTR_FTS_BITS : Nat := FTS_CTR_BITS
def M_FTS        : Nat := 33554432
def SKIP_TOP_LAYER : Nat := 3
def R_BITS : Nat := 97

def bgsCap : Nat → Nat
  | 0 => 5
  | 1 => 6
  | 2 => 7
  | 3 => 6
  | 4 => 5
  | _ => 8

def bgsLayerOwners (s : Nat) : Nat := if s = 0 then BGS_O else BGS_O_MID
def BGS_LEAF_GUARD_TOP_LAYER : Nat := BGS_R - 1
def FTS_NODES : Nat := 58
def BGS_NODES : Nat := FTS_NODES
def TOTAL_NODES : Nat := 179

def FRAC_C        : Nat := 138
def FRAC_1        : Nat := 150
def FRAC_D        : Nat := FRAC_C
def FRAC_HI       : Nat := 138
def STEP1_HI      : Nat := 150
def CHAIN_LO_BITS  : Nat := 121
def MERKLE_LO_BITS : Nat := 120
def STEP1_LO_BITS  : Nat := 121
def M_CHAIN       : Nat := FRAC_C * 2 ^ CHAIN_LO_BITS
def M_MERKLE      : Nat := FRAC_C * 2 ^ MERKLE_LO_BITS
def M_SLOT        : Nat := FRAC_1 * 2 ^ CHAIN_LO_BITS
def T_FTS         : Nat := 2 ^ 25
def CHAIN_RADIX  : Nat := 138 * 2 ^ 121
def MERKLE_RADIX : Nat := 138 * 2 ^ 120
def STEP1_RADIX  : Nat := 150 * 2 ^ 121

theorem chainRadix_eq_mChain : CHAIN_RADIX = M_CHAIN := by decide

def WIRE_HI        : Nat := 69
def CHAIN_WIRE_LO  : Nat := 122
def MERKLE_WIRE_LO : Nat := 121
def STEP1_WIRE_LO  : Nat := 121

theorem wire_split : CHAIN_RADIX = WIRE_HI * 2 ^ CHAIN_WIRE_LO ∧
    MERKLE_RADIX = WIRE_HI * 2 ^ MERKLE_WIRE_LO ∧ STEP1_RADIX = STEP1_HI * 2 ^ STEP1_WIRE_LO := by decide

def STEP1_SLOTS  : Nat := 13
def CHAIN_SLOTS  : Nat := 125
def MERKLE_SLOTS : Nat := 41

def SMALL_BITS          : Nat := 1189
def BIT_STEP1           : Nat := 1189
def BIT_R               : Nat := 2762
def BIT_CHAIN_LO        : Nat := 2859
def BIT_MERKLE_LO       : Nat := 18109
def BIT_PAD             : Nat := 22991
def SMALL_DIGITS        : Nat := 183
def SMALL_LIMBS         : Nat := 38
def SMALL_TOP_LIMB_BITS : Nat := 5
def BIT_RAW             : Nat := SMALL_BITS
def PAD_BITS            : Nat := 1
def N_WIRE_NODES        : Nat := 180
def N_WIRE_SLOT         : Nat := 13
def N_WIRE_CHAIN        : Nat := 125
def N_WIRE_MERKLE       : Nat := 41

/-- Gate carry and layer carries: the last Merkle slot `40` = `auth[3][8]` (the level-`8` sibling of the top tree)
    `x = g + 2^16 · (r + 2^42 · q)` sends only `r` (`MERKLE_GC_LO = 42` raw bits) and the radix-`64` quotient digit
    `sq`; its low `GC_BITS = 16` bits `g` are the `H_msg` gate bits `gate40 >> 24`, and the `GC_Q_BITS = 63`-bit
    range of `q < 69 · 2^63` rides as the four layer digits (`Carry1/TopNode.lean`). -/
def GC_SLOT : Nat := 40
def GC_BITS : Nat := 16
def GC_LEVEL : Nat := 8
def MERKLE_GC_LO : Nat := 42
def GC_Q_BITS : Nat := 63

theorem gc_split : GC_BITS + MERKLE_GC_LO + GC_Q_BITS = MERKLE_WIRE_LO := by decide

theorem wire_bits : BIT_RAW + 121 * N_WIRE_SLOT + R_BITS + 122 * N_WIRE_CHAIN +
    121 * N_WIRE_MERKLE = BIT_PAD + GC_BITS + GC_Q_BITS ∧ BIT_PAD + PAD_BITS = 8 * S_BYTES := by decide

theorem wire_bits_ext : BIT_RAW + STEP1_WIRE_LO * STEP1_SLOTS + R_BITS + CHAIN_WIRE_LO * CHAIN_SLOTS +
    MERKLE_WIRE_LO * (MERKLE_SLOTS - 1) + MERKLE_GC_LO = BIT_PAD ∧ BIT_PAD + PAD_BITS = 8 * S_BYTES ∧
    BIT_STEP1 + STEP1_WIRE_LO * STEP1_SLOTS = BIT_R ∧ BIT_R + R_BITS = BIT_CHAIN_LO ∧
    BIT_CHAIN_LO + CHAIN_WIRE_LO * CHAIN_SLOTS = BIT_MERKLE_LO ∧
    32 * (SMALL_LIMBS - 1) + SMALL_TOP_LIMB_BITS = SMALL_BITS := by decide

def bgsLayerSigBase (s : Nat) : Nat := (BGS_R - 1 - s) * (BGS_L + 1)
def BGS_OTREE_SIG_BASE : Nat := 54

def htSigBase : Nat → Nat
  | 0 => 58
  | 1 => 87
  | 2 => 116
  | 3 => 148
  | _ => 179

def htOthBase : Nat → Nat
  | 0 => 45
  | 1 => 64
  | 2 => 83
  | 3 => 104
  | _ => 125

def htAuthBase : Nat → Nat
  | 0 => 4
  | 1 => 13
  | 2 => 22
  | 3 => 32
  | _ => 41

theorem htOthBase_step (l : Nat) (hl : l < D_LAYERS) : htOthBase l + (htL l - 1) = htOthBase (l + 1) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

theorem htAuthBase_step (l : Nat) (hl : l < D_LAYERS) : htAuthBase l + htHeight l = htAuthBase (l + 1) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

def TAG_CIRCUIT : Nat := 0
def TAG_PRF     : Nat := 1
def TAG_PRF_MSG : Nat := 2
def TAG_H_MSG   : Nat := 3
def TAG_H_WOTS  : Nat := 4

def KIND_F_HT       : Nat := 0
def KIND_WOTS_LEAF  : Nat := 1
def KIND_H_HT       : Nat := 2
def KIND_BGS_GUARD  : Nat := 3
def KIND_BGS_LEAF   : Nat := 4
def KIND_BGS_NODE   : Nat := 5
def KIND_BGS_MERKLE : Nat := 6

def BGS_OWNER_BLOCKS  : Nat := 681
def BGS_OWNER7_BLOCKS : Nat := 649
def BGS_GRAPH_BLOCKS  : Nat := 708255
def BGS_SIGN_BLOCKS   : Nat := 704158
def BGS_VERIFY_BLOCKS : Nat := 443
def FTS_VERIFY_BLOCKS : Nat := 444
def KEYGEN_BLOCKS     : Nat := 394507
def htTreeCost : Nat → Nat
  | 0 => 664062
  | 1 => 664062
  | 2 => 964606
  | _ => 394507
def SIGN_FIXED_BLOCKS : Nat := 3391396
def VERIFY_MAX_BLOCKS : Nat := 2352

theorem keygen_blocks_le : KEYGEN_BLOCKS ≤ BUDGET_KEYGEN := by decide
theorem verify_blocks_le :
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * VERIFY_MAX_BLOCKS ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * PUB_BYTES := by decide
theorem verify_cycles_limit : C_LIMIT ≤ PUB_BYTES * VERIFICATION_CYCLES_PER_BYTE := by decide

abbrev Node := BitVec 129
def CHAIN_RADIX_VAL : Nat := CHAIN_RADIX

def nodeLo (x : Node) : BitVec 128 := x.extractLsb' 0 128
def nodeLo0 (x : Node) : BitVec 64 := x.extractLsb' 0 64
def nodeLo1 (x : Node) : BitVec 64 := x.extractLsb' 64 64
def nodeHi (x : Node) : Bool := x.getLsbD 128
def nodeHiBit (x : Node) : Nat := if nodeHi x then 1 else 0

def mkNode (lo : BitVec 128) (hi : Bool) : Node :=
  BitVec.ofBool hi ++ lo

def mkNodeWords (lo0 lo1 : BitVec 64) (hi : Bool) : Node :=
  BitVec.cast (by decide) (BitVec.ofBool hi ++ (lo1 ++ lo0))

def seedNode (lo : BitVec 128) : Node := mkNode lo false
def ansNode (a : BitVec 256) : Node := a.extractLsb' 0 129

theorem nodeLo_mkNode (lo : BitVec 128) (hi : Bool) : nodeLo (mkNode lo hi) = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [nodeLo, mkNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add]
  simp [hi']

theorem nodeHi_mkNode (lo : BitVec 128) (hi : Bool) : nodeHi (mkNode lo hi) = hi := by
  simp only [nodeHi, mkNode, BitVec.getLsbD_append]
  simp

theorem mkNode_eta (x : Node) : mkNode (nodeLo x) (nodeHi x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [mkNode, nodeLo, nodeHi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    Nat.zero_add]
  by_cases h : i < 128
  · simp [h]
  · have h128 : i = 128 := by omega
    simp [h128]

theorem node_ext {x y : Node} (hlo : nodeLo x = nodeLo y) (hhi : nodeHi x = nodeHi y) : x = y := by
  rw [← mkNode_eta x, ← mkNode_eta y, hlo, hhi]

theorem node_ext_words {x y : Node}
    (h0 : nodeLo0 x = nodeLo0 y) (h1 : nodeLo1 x = nodeLo1 y) (hhi : nodeHi x = nodeHi y) :
    x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  by_cases hlt64 : i < 64
  · have := congrArg (fun v : BitVec 64 => v.getLsbD i) h0
    simpa [nodeLo0, hlt64] using this
  · by_cases hlt128 : i < 128
    · have := congrArg (fun v : BitVec 64 => v.getLsbD (i - 64)) h1
      have hsub : 64 + (i - 64) = i := by omega
      simpa [nodeLo1, show i - 64 < 64 by omega, hsub] using this
    · have h128 : i = 128 := by omega
      simpa [nodeHi, h128] using hhi

theorem nodeLo0_mkNodeWords (lo0 lo1 : BitVec 64) (hi : Bool) :
    nodeLo0 (mkNodeWords lo0 lo1 hi) = lo0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [nodeLo0, mkNodeWords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
    BitVec.getLsbD_append, Nat.zero_add]
  simp [hi', show i < 128 by omega]

theorem nodeLo1_mkNodeWords (lo0 lo1 : BitVec 64) (hi : Bool) :
    nodeLo1 (mkNodeWords lo0 lo1 hi) = lo1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [nodeLo1, mkNodeWords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
    BitVec.getLsbD_append]
  have h1 : 64 + i < 128 := by omega
  have h2 : ¬ (64 + i < 64) := by omega
  have h3 : 64 + i - 64 = i := by omega
  simp [hi', h1, h2, h3]

theorem nodeHi_mkNodeWords (lo0 lo1 : BitVec 64) (hi : Bool) :
    nodeHi (mkNodeWords lo0 lo1 hi) = hi := by
  simp only [nodeHi, mkNodeWords, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  simp

theorem mkNodeWords_eta (x : Node) : mkNodeWords (nodeLo0 x) (nodeLo1 x) (nodeHi x) = x :=
  node_ext_words (nodeLo0_mkNodeWords _ _ _) (nodeLo1_mkNodeWords _ _ _) (nodeHi_mkNodeWords _ _ _)

theorem nodeLo0_ansNode (a : BitVec 256) : nodeLo0 (ansNode a) = a.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [nodeLo0, ansNode, hi']

theorem nodeLo1_ansNode (a : BitVec 256) : nodeLo1 (ansNode a) = a.extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [nodeLo1, ansNode, hi']

theorem nodeHi_ansNode (a : BitVec 256) : nodeHi (ansNode a) = (a.extractLsb' 128 64 &&& 1 == 1) := by
  simp only [nodeHi, ansNode, BitVec.getLsbD_extractLsb', show (128 : Nat) < 129 by decide,
    decide_true, Bool.true_and, Nat.zero_add]
  have h1 : (a.extractLsb' 128 64 &&& 1).getLsbD 0 = a.getLsbD 128 := by simp
  have hhi : ∀ j, j < 64 → j ≠ 0 → (a.extractLsb' 128 64 &&& 1).getLsbD j = false := by
    intro j hj hne
    simp [BitVec.getLsbD_and, BitVec.getLsbD_one, hne]
  cases ha : a.getLsbD 128
  · have hzero : a.extractLsb' 128 64 &&& 1 = 0 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      by_cases hne : j = 0
      · subst hne; rw [h1, ha]; simp
      · rw [hhi j hj hne]; simp
    rw [hzero]; rfl
  · have hone : a.extractLsb' 128 64 &&& 1 = 1 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      by_cases hne : j = 0
      · subst hne; rw [h1, ha]; simp
      · rw [hhi j hj hne]; simp [BitVec.getLsbD_one, hne]
    rw [hone]; rfl

irreducible_def node129Of (a : BitVec 256) : Node := a.extractLsb' 0 129
irreducible_def chainNodeOf (a : BitVec 256) : Node :=
  BitVec.ofNat 129 ((a.extractLsb' 0 121).toNat + ((a.extractLsb' 128 64).toNat % 138) * 2 ^ 121)
irreducible_def merkleNodeOf (a : BitVec 256) : Node :=
  BitVec.ofNat 129 ((a.extractLsb' 0 120).toNat + ((a.extractLsb' 128 64).toNat % 138) * 2 ^ 120)
irreducible_def step1NodeOf (a : BitVec 256) : Node :=
  BitVec.ofNat 129 ((a.extractLsb' 0 121).toNat + ((a.extractLsb' 128 64).toNat % 150) * 2 ^ 121)

theorem node129Of_eq_ansNode (a : BitVec 256) : node129Of a = ansNode a := by
  rw [node129Of_def]; rfl

theorem seedNode_toNat (lo : BitVec 128) : (seedNode lo).toNat = lo.toNat := by
  simp only [seedNode, mkNode, BitVec.ofBool_false]
  rw [BitVec.toNat_append]
  simp

theorem seedNode_eq_setWidth (lo : BitVec 128) : seedNode lo = lo.setWidth 129 := by
  apply BitVec.eq_of_toNat_eq
  rw [seedNode_toNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans lo.isLt (by decide))]

theorem chainNodeOf_toNat (a : BitVec 256) :
    (chainNodeOf a).toNat = (a.extractLsb' 0 121).toNat + ((a.extractLsb' 128 64).toNat % 138) * 2 ^ 121 := by
  rw [chainNodeOf_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := (a.extractLsb' 0 121).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 138 ≤ 137 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have : ((a.extractLsb' 128 64).toNat % 138) * 2 ^ 121 ≤ 137 * 2 ^ 121 := Nat.mul_le_mul_right _ h2
  calc _ < 2 ^ 121 + 137 * 2 ^ 121 := by omega
    _ ≤ 2 ^ 129 := by norm_num

theorem merkleNodeOf_toNat (a : BitVec 256) :
    (merkleNodeOf a).toNat = (a.extractLsb' 0 120).toNat + ((a.extractLsb' 128 64).toNat % 138) * 2 ^ 120 := by
  rw [merkleNodeOf_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := (a.extractLsb' 0 120).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 138 ≤ 137 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have : ((a.extractLsb' 128 64).toNat % 138) * 2 ^ 120 ≤ 137 * 2 ^ 120 := Nat.mul_le_mul_right _ h2
  calc _ < 2 ^ 120 + 137 * 2 ^ 120 := by omega
    _ ≤ 2 ^ 129 := by norm_num

def InChain (x : Node) : Prop := x.toNat < CHAIN_RADIX
def InMerkle (x : Node) : Prop := x.toNat < MERKLE_RADIX

theorem inChain_chainNodeOf (a : BitVec 256) : InChain (chainNodeOf a) := by
  unfold InChain CHAIN_RADIX
  rw [chainNodeOf_toNat]
  have h1 := (a.extractLsb' 0 121).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 138 ≤ 137 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have : ((a.extractLsb' 128 64).toNat % 138) * 2 ^ 121 ≤ 137 * 2 ^ 121 := Nat.mul_le_mul_right _ h2
  omega

theorem inMerkle_merkleNodeOf (a : BitVec 256) : InMerkle (merkleNodeOf a) := by
  unfold InMerkle MERKLE_RADIX
  rw [merkleNodeOf_toNat]
  have h1 := (a.extractLsb' 0 120).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 138 ≤ 137 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have : ((a.extractLsb' 128 64).toNat % 138) * 2 ^ 120 ≤ 137 * 2 ^ 120 := Nat.mul_le_mul_right _ h2
  omega

theorem inChain_seedNode (lo : BitVec 128) : InChain (seedNode lo) := by
  unfold InChain CHAIN_RADIX
  rw [seedNode_toNat]
  exact lt_trans lo.isLt (by norm_num)

theorem step1NodeOf_toNat (a : BitVec 256) :
    (step1NodeOf a).toNat = (a.extractLsb' 0 121).toNat + ((a.extractLsb' 128 64).toNat % 150) * 2 ^ 121 := by
  rw [step1NodeOf_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := (a.extractLsb' 0 121).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 150 ≤ 149 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have : ((a.extractLsb' 128 64).toNat % 150) * 2 ^ 121 ≤ 149 * 2 ^ 121 := Nat.mul_le_mul_right _ h2
  calc _ < 2 ^ 121 + 149 * 2 ^ 121 := by omega
    _ ≤ 2 ^ 129 := by norm_num

def InStep1 (x : Node) : Prop := x.toNat < STEP1_RADIX

theorem inStep1_step1NodeOf (a : BitVec 256) : InStep1 (step1NodeOf a) := by
  unfold InStep1 STEP1_RADIX
  rw [step1NodeOf_toNat]
  have h1 := (a.extractLsb' 0 121).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 150 ≤ 149 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have : ((a.extractLsb' 128 64).toNat % 150) * 2 ^ 121 ≤ 149 * 2 ^ 121 := Nat.mul_le_mul_right _ h2
  omega

theorem inStep1_of_inChain {x : Node} (h : InChain x) : InStep1 x := by
  unfold InChain CHAIN_RADIX at h; unfold InStep1 STEP1_RADIX; omega

theorem inStep1_seedNode (lo : BitVec 128) : InStep1 (seedNode lo) :=
  inStep1_of_inChain (inChain_seedNode lo)

theorem inStep1_zero : InStep1 (0 : Node) := by unfold InStep1 STEP1_RADIX; simp

abbrev RVal := BitVec 97

def rOfAns (a : BitVec 256) : RVal := a.extractLsb' 0 97
def rAt (r0 : RVal) (i : Nat) : RVal := r0 + BitVec.ofNat 97 i

theorem rAt_toNat (r0 : RVal) (i : Nat) : (rAt r0 i).toNat = (r0.toNat + i) % 2 ^ 97 := by
  unfold rAt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]

theorem rAt_inj {r0 : RVal} {i j : Nat} (hi : i < 2 ^ 27) (hj : j < 2 ^ 27) (h : rAt r0 i = rAt r0 j) :
    i = j := by
  have h1 := congrArg BitVec.toNat h
  rw [rAt_toNat, rAt_toNat] at h1
  have := Nat.ModEq.add_left_cancel' r0.toNat h1
  unfold Nat.ModEq at this
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 97), Nat.mod_eq_of_lt (by omega : j < 2 ^ 97)] at this
  exact this

theorem inChain_zero : InChain (0 : Node) := by unfold InChain CHAIN_RADIX; simp
theorem inMerkle_zero : InMerkle (0 : Node) := by unfold InMerkle MERKLE_RADIX; simp

end ShrincsGolfCandidate.Bgs4
