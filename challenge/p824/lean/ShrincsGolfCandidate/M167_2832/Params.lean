-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolf
import Mathlib.Data.BitVec
import Mathlib.Tactic.NormNum

/-!
<<<<<<< ours
# Pilot parameters (2,831-byte wire; 2,832-byte Wide codec)
||||||| base
# `M167_2832` (`S = 2,832 B`, `n = 176`, 100% Zero-Concentration Pure-Additive) Parameters
=======
# `M167_2832` (`S = 2,825 B`, `n = 176`, 100% Zero-Concentration Pure-Additive) Parameters
>>>>>>> theirs

Bit-exact contract constants matching `handoff_wave3/WIRE_AND_SPEC.md`, `occ_bounds.json`,
`wave3_ref.py`, `wave3_ref.c`, and `test_vectors.json`:
<<<<<<< ours
- Signature size: `S_BYTES = 2,831 B` (`22,648` bits); Wide has one extra byte.
- Radices: `M_a = 167 * 2^120` (byte-aligned `lo_a = 120` = 15 B),
  `M_c = 167 * 2^121`, `M_1 = 241 * 2^121` (all `≤ 2^129`).
- Randomizer: `R_BITS = 97` (`ZMod (2^97)`), `M_FTS = 2^26`, `REJ_CAP = 19`.
||||||| base
- Signature size: `S_BYTES = 2,832 B` (`22,656` bits).
- Radices: `M_a = 167 * 2^120` (byte-aligned `lo_a = 120` = 15 B),
  `M_c = 167 * 2^121`, `M_1 = 241 * 2^121` (all `≤ 2^129`).
- Randomizer: `R_BITS = 97` (`ZMod (2^97)`), `M_FTS = 2^26`, `REJ_CAP = 19`.
=======
- Signature size: `S_BYTES = 2,825 B` (`22,600` bits).
- Radices: `M_a = 136 * 2^120` (byte-aligned `lo_a = 120` = 15 B),
  `M_c = 136 * 2^121`, `M_1 = 146 * 2^121` (all `≤ 2^129`).
- Randomizer: `R_BITS = 96` (`ZMod (2^96)`), `M_FTS = 2^26`, `REJ_CAP = 19`.
>>>>>>> theirs
- Hypertree: `D = 4`, `H = [10, 10, 9, 9]`, `N = [992, 992, 512, 416]` (all `32 | N_l`),
  `L = [22, 22, 21, 22]`, `W = [43, 43, 53, 43]`, `V = [419, 419, 471, 419]`,
  `B = [23, 23, 30, 92]`, `PR_T = [80000, 200, 18, 2]`, `M_PR = 209,076,912,225`,
  `K_HIT_144 = 123,361`, `T_l = [42176, 42176, 35297, 42176]`,
  `R_l = [672396, 672396, 733984, 2689581]`, `WOTS_LEAF = 6` blocks on all 4 layers.
- Zero-Guard Sparse De Bruijn FTS (`u = 16`, `u_log = 4`, `BGS_R = 12`, 47 chains):
  - `r = 0`: `L = 4` GL `(7,9,10,10)/12`, `N_0 = 402` (`16` owners).
  - `r = 1..10`: `L = 4` GL `(7,8,8,4)/10`, `N_m = 212` (`256` owners).
  - `r = 11`: `L = 2` Guarded+`lgt` `(10,16,20)/21`, `N_l = 171` (`256` owners, `4` leaves/owner).
- `H_msg` Top-Tree Gate Carry: `T_MSG = 128,500`, `M1_BASE = 858,793,806`, `Q1 = 20,976,395`,
  `NM5 = 212^5`, `Q2 = 43,076,500`, `K_MSG = 7,031,826,297`, `GATE_LIM = 903,589,679,164,500`.
-/

namespace ShrincsGolfCandidate.M167_2832

open ShrincsGolf

/-! ### Top-level sizes and security parameters -/

<<<<<<< ours
abbrev S_BYTES : Nat := 2831
abbrev WIDE_BYTES : Nat := 2832
/-- Top padding candidates, including the ordinary (zero-tweak) right half. -/
abbrev TOP_TRIALS : Nat := 32768
||||||| base
abbrev S_BYTES : Nat := 2832
=======
abbrev S_BYTES : Nat := 2825
>>>>>>> theirs
abbrev m167Sizes : Sizes := ⟨S_BYTES⟩

abbrev R_BITS : Nat := 96
abbrev RVal := BitVec R_BITS
abbrev Node := BitVec 129

abbrev M_FTS : Nat := 2 ^ 26
abbrev REJ_CAP : Nat := 19
abbrev LIFETIME_SIGN : Nat := 2 ^ 40
abbrev R97_EARLY_CAP : Nat := 2 ^ 32 + 2 ^ 21
abbrev LOAD_R97 : Nat := LIFETIME_SIGN + R97_EARLY_CAP

/-! ### Exact node radices (`M_a = 136*2^120`, `M_c = 136*2^121`, `M_1 = 146*2^121`) -/

abbrev HI_A : Nat := 136
abbrev HI_1 : Nat := 146
abbrev LO_A : Nat := 120
abbrev LO_C : Nat := 121

abbrev MERKLE_RADIX : Nat := HI_A * 2 ^ LO_A
abbrev CHAIN_RADIX : Nat := HI_A * 2 ^ LO_C
abbrev STEP1_RADIX : Nat := HI_1 * 2 ^ LO_C

/-- Predicates characterizing in-range 129-bit nodes. -/
def InMerkle (x : Node) : Prop := x.toNat < MERKLE_RADIX
def InChain (x : Node) : Prop := x.toNat < CHAIN_RADIX
def InStep1 (x : Node) : Prop := x.toNat < STEP1_RADIX

instance (x : Node) : Decidable (InMerkle x) := inferInstanceAs (Decidable (x.toNat < MERKLE_RADIX))
instance (x : Node) : Decidable (InChain x) := inferInstanceAs (Decidable (x.toNat < CHAIN_RADIX))
instance (x : Node) : Decidable (InStep1 x) := inferInstanceAs (Decidable (x.toNat < STEP1_RADIX))

theorem merkleRadix_lt : MERKLE_RADIX < 2 ^ 128 := by norm_num
theorem chainRadix_lt : CHAIN_RADIX < 2 ^ 129 := by norm_num
theorem step1Radix_lt : STEP1_RADIX < 2 ^ 129 := by norm_num

/-! ### Node decomposition & hash-to-node reductions (bit-exact with `wave3_ref.c`) -/

def nodeLo0 (x : Node) : BitVec 64 := x.extractLsb' 0 64
def nodeLo1 (x : Node) : BitVec 64 := x.extractLsb' 64 64
def nodeHiBit (x : Node) : Nat := if x.getLsbD 128 then 1 else 0

theorem node_eq_of_parts {x y : Node}
    (h0 : nodeLo0 x = nodeLo0 y) (h1 : nodeLo1 x = nodeLo1 y)
    (h2 : nodeHiBit x = nodeHiBit y) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h64 : i < 64
  · have := congrArg (fun v => v.getLsbD i) h0
    simpa [nodeLo0, h64] using this
  · by_cases h128 : i < 128
    · have := congrArg (fun v => v.getLsbD (i - 64)) h1
      simpa [nodeLo1, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega] using this
    · have hiEq : i = 128 := by omega
      subst hiEq
      unfold nodeHiBit at h2
      cases hx : x.getLsbD 128 <;> cases hy : y.getLsbD 128 <;> simp_all

/-- Chain node reduction (`M_c = 136 * 2^121`): `lo = ans[0..121)`, `hi = w2 % 136`. -/
def chainNodeOf (ans : BitVec 256) : Node :=
  BitVec.ofNat 129 ((ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ 121)

/-- Step-1 node reduction (`M_1 = 146 * 2^121`): `lo = ans[0..121)`, `hi = w2 % 146`. -/
def step1NodeOf (ans : BitVec 256) : Node :=
  BitVec.ofNat 129 ((ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % HI_1) * 2 ^ 121)

/-- Merkle node reduction (`M_a = 136 * 2^120`, byte-aligned 15 B): `lo = ans[0..120)`, `hi = w2 % 136`. -/
def merkleNodeOf (ans : BitVec 256) : Node :=
  BitVec.ofNat 129 ((ans.extractLsb' 0 120).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ 120)

/-- Step-0 128-bit seed embedded as a 129-bit node (bit 128 = 0). -/
def seedNode (lo : BitVec 128) : Node := lo.setWidth 129

/-- Public key root: low 128 bits of the top HT layer-3 root hash. -/
def pkRootOf (ans : BitVec 256) : PublicKey := ans.extractLsb' 0 128

/-- Extract 96-bit base randomizer `r0` from `PRF_msg` answer. -/
def rOfAns (ans : BitVec 256) : RVal := ans.extractLsb' 0 R_BITS

/-- Advance 96-bit randomizer: `(r0 + i) mod 2^96`. -/
def rAt (r0 : RVal) (i : Nat) : RVal := r0 + BitVec.ofNat R_BITS i

theorem chainNodeOf_toNat (ans : BitVec 256) :
    (chainNodeOf ans).toNat =
      (ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ 121 := by
  unfold chainNodeOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := (ans.extractLsb' 0 121).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_A < HI_A := Nat.mod_lt _ (by decide)
  have h3 : ((ans.extractLsb' 128 64).toNat % HI_A + 1) * 2 ^ 121 ≤ HI_A * 2 ^ 121 :=
    Nat.mul_le_mul_right _ h2
  have h4 : HI_A * 2 ^ 121 < 2 ^ 129 := chainRadix_lt
  omega

theorem step1NodeOf_toNat (ans : BitVec 256) :
    (step1NodeOf ans).toNat =
      (ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % HI_1) * 2 ^ 121 := by
  unfold step1NodeOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := (ans.extractLsb' 0 121).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_1 < HI_1 := Nat.mod_lt _ (by decide)
  have h3 : ((ans.extractLsb' 128 64).toNat % HI_1 + 1) * 2 ^ 121 ≤ HI_1 * 2 ^ 121 :=
    Nat.mul_le_mul_right _ h2
  have h4 : HI_1 * 2 ^ 121 < 2 ^ 129 := step1Radix_lt
  omega

theorem merkleNodeOf_toNat (ans : BitVec 256) :
    (merkleNodeOf ans).toNat =
      (ans.extractLsb' 0 120).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ 120 := by
  unfold merkleNodeOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := (ans.extractLsb' 0 120).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_A < HI_A := Nat.mod_lt _ (by decide)
  have h3 : ((ans.extractLsb' 128 64).toNat % HI_A + 1) * 2 ^ 120 ≤ HI_A * 2 ^ 120 :=
    Nat.mul_le_mul_right _ h2
  have h4 : HI_A * 2 ^ 120 < 2 ^ 128 := merkleRadix_lt
  omega

theorem inChain_chainNodeOf (ans : BitVec 256) : InChain (chainNodeOf ans) := by
  unfold InChain CHAIN_RADIX; rw [chainNodeOf_toNat]
  have h1 : (ans.extractLsb' 0 121).toNat < 2 ^ 121 := (ans.extractLsb' 0 121).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_A < HI_A := Nat.mod_lt _ (by decide)
  have h3 : ((ans.extractLsb' 128 64).toNat % HI_A + 1) * 2 ^ 121 ≤ HI_A * 2 ^ 121 :=
    Nat.mul_le_mul_right _ h2
  change _ < HI_A * 2 ^ 121
  linarith

theorem inStep1_step1NodeOf (ans : BitVec 256) : InStep1 (step1NodeOf ans) := by
  unfold InStep1 STEP1_RADIX; rw [step1NodeOf_toNat]
  have h1 : (ans.extractLsb' 0 121).toNat < 2 ^ 121 := (ans.extractLsb' 0 121).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_1 < HI_1 := Nat.mod_lt _ (by decide)
  have h3 : ((ans.extractLsb' 128 64).toNat % HI_1 + 1) * 2 ^ 121 ≤ HI_1 * 2 ^ 121 :=
    Nat.mul_le_mul_right _ h2
  change _ < HI_1 * 2 ^ 121
  linarith

theorem inMerkle_merkleNodeOf (ans : BitVec 256) : InMerkle (merkleNodeOf ans) := by
  unfold InMerkle MERKLE_RADIX; rw [merkleNodeOf_toNat]
  have h1 : (ans.extractLsb' 0 120).toNat < 2 ^ 120 := (ans.extractLsb' 0 120).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_A < HI_A := Nat.mod_lt _ (by decide)
  have h3 : ((ans.extractLsb' 128 64).toNat % HI_A + 1) * 2 ^ 120 ≤ HI_A * 2 ^ 120 :=
    Nat.mul_le_mul_right _ h2
  change _ < HI_A * 2 ^ 120
  linarith

theorem merkle_hiBit_zero {x : Node} (hx : InMerkle x) : nodeHiBit x = 0 := by
  unfold nodeHiBit
  have hlt : x.toNat < 2 ^ 128 := lt_trans hx merkleRadix_lt
  have hbit : x.getLsbD 128 = false := by
    rw [← BitVec.testBit_toNat]
    exact Nat.testBit_lt_two_pow hlt
  rw [hbit]; rfl

/-! ### Wire tags & circuit kinds (identical to `origin/master` `Bgs4/Wire.lean`) -/

abbrev TAG_CIRCUIT : Nat := 0
abbrev TAG_PRF     : Nat := 1
abbrev TAG_PRF_MSG : Nat := 2
abbrev TAG_H_MSG   : Nat := 3
abbrev TAG_H_WOTS  : Nat := 4

abbrev KIND_F_HT       : Nat := 0
abbrev KIND_WOTS_LEAF  : Nat := 1
abbrev KIND_H_HT       : Nat := 2
abbrev KIND_BGS_GUARD  : Nat := 3
abbrev KIND_BGS_LEAF   : Nat := 4
abbrev KIND_BGS_NODE   : Nat := 5
abbrev KIND_BGS_MERKLE : Nat := 6

/-! ### Hypertree parameters (`D = 4`, `H = [10,10,9,9]`, `N = [992,992,512,416]`) -/

abbrev D_LAYERS : Nat := 4
abbrev H_TOTAL : Nat := 38
abbrev HT_INST : Nat := 992 * 992 * 512 * 416
abbrev M_PR : Nat := 209076912225
abbrev K_HIT_144 : Nat := 123361

def htHeight : Nat → Nat
  | 0 => 10
  | 1 => 10
  | 2 => 9
  | _ => 9

def htBitOffset : Nat → Nat
  | 0 => 0
  | 1 => 10
  | 2 => 20
  | _ => 29

def htTreeBits : Nat → Nat
  | 0 => 28
  | 1 => 18
  | 2 => 9
  | _ => 0

def htN : Nat → Nat
  | 0 => 992
  | 1 => 992
  | 2 => 512
  | _ => 416

def htL : Nat → Nat
  | 0 => 22
  | 1 => 22
  | 2 => 21
  | _ => 22

def htHalfL0 : Nat → Nat
  | 2 => 10
  | _ => 11

def htHalfL1 : Nat → Nat
  | _ => 11

def htW : Nat → Nat
  | 2 => 53
  | _ => 43

def htV : Nat → Nat
  | 2 => 471
  | _ => 419

def htPrBits : Nat → Nat
  | 0 => 23
  | 1 => 23
  | 2 => 30
  | _ => 92

def htPrT : Nat → Nat
  | 0 => 80000
  | 1 => 200
  | 2 => 18
  | _ => 2

/-- Unranked WOTS+C carry radix `T_l = floor(M_a / N_HTX l)`. -/
def htCarryT : Nat → Nat
  | 2 => 35297
  | _ => 42176

/-- WOTS+C grinding cap `R_l` (`k = (1,1,1,1)`). -/
def htMaxCtr : Nat → Nat
  | 0 => 672396
  | 1 => 672396
  | 2 => 733984
  | _ => 2689581

/-- Exact number of valid `C=1` WOTS+C codewords (`sum = V`, `count(w-2) ≤ 1`). -/
abbrev N_HTX_0 : Nat := 4286127012070756289282200381174720
abbrev N_HTX_2 : Nat := 5121481004616311638767084951349019

def N_HTX : Nat → Nat
  | 2 => N_HTX_2
  | _ => N_HTX_0

/-- WOTS+C leaf compression blocks: 6 blocks (48 words, `2 + 2*22 = 46 ≤ 48`) on all 4 layers. -/
abbrev WOTS_LEAF_BLOCKS : Nat := 6

/-- `auth0_rem` top-digit radix above 104 raw bits: `ceil(ceil(M_a / T_l) / 2^104)`. -/
def htAuth0RemLim (l : Nat) : Nat := (MERKLE_RADIX + htCarryT l - 1) / htCarryT l

def htAuth0HiRadix : Nat → Nat
  | 2 => 253
  | _ => 212

/-- Hypertree leaf and tree index from packed 38-bit `pos`. -/
def htLeaf (l pos : Nat) : Nat := (pos / 2 ^ htBitOffset l) % 2 ^ htHeight l
def htTree (l pos : Nat) : Nat := pos / 2 ^ (htBitOffset l + htHeight l)

theorem htL_eq_half_add (l : Nat) : htL l = htHalfL0 l + htHalfL1 l := by
  rcases l with _ | _ | _ | _ | k <;> simp [htL, htHalfL0, htHalfL1]

theorem htN_le_pow (l : Nat) : htN l ≤ 2 ^ htHeight l := by
  rcases l with _ | _ | _ | _ | k <;> simp [htN, htHeight]

theorem htN_div32 (l : Nat) : htN l % 32 = 0 := by
  rcases l with _ | _ | _ | _ | k <;> simp [htN]

theorem htMaxCtr_pos (l : Nat) : 0 < htMaxCtr l := by
  rcases l with _ | _ | _ | _ | k <;> simp [htMaxCtr]

theorem htCarryT_pos (l : Nat) : 0 < htCarryT l := by
  rcases l with _ | _ | _ | _ | k <;> simp [htCarryT]

theorem nHtx_pos (l : Nat) : 0 < N_HTX l := by
  rcases l with _ | _ | _ | _ | k <;> simp [N_HTX, N_HTX_0, N_HTX_2]

/-! ### Zero-Guard Sparse De Bruijn BGS-CC FTS parameters (`u = 16`, `R = 12`, `L11 = 2 G+lgt`) -/

abbrev BGS_U : Nat := 16
abbrev BGS_U_LOG : Nat := 4
abbrev BGS_ROUNDS : Nat := 12

abbrev BGS_E0 : Nat := 12
abbrev BGS_EM : Nat := 10
abbrev BGS_EL : Nat := 21

abbrev BGS_N0 : Nat := 402
abbrev BGS_NM : Nat := 212
abbrev BGS_NL : Nat := 171

def cap0 : Nat → Nat
  | 0 => 7 | 1 => 9 | 2 => 10 | 3 => 10 | _ => 0

def capM : Nat → Nat
  | 0 => 7 | 1 => 8 | 2 => 8 | 3 => 4 | _ => 0

def capL : Nat → Nat
  | 0 => 10 | 1 => 16 | 2 => 20 | _ => 0

/-- Round `ri ∈ 0..11` depth `L` (`4` for `r = 0..10`, `2` for `r = 11`). -/
def bgsRoundL (ri : Nat) : Nat := if ri = 11 then 2 else 4

/-- Round `ri ∈ 0..11` cap at index `d` (`d < 4` for `r = 0..10`; `d < 3` for `r = 11`, `d = 2` is guard). -/
def bgsRoundCap (ri d : Nat) : Nat :=
  if ri = 0 then cap0 d else if ri = 11 then capL d else capM d

/-- Round `ri ∈ 0..11` target digit sum `E`. -/
def bgsRoundE (ri : Nat) : Nat :=
  if ri = 0 then BGS_E0 else if ri = 11 then BGS_EL else BGS_EM

/-- Round `ri ∈ 0..11` codebook size `N`. -/
def bgsRoundN (ri : Nat) : Nat :=
  if ri = 0 then BGS_N0 else if ri = 11 then BGS_NL else BGS_NM

/-! ### 4-Word `H_msg` Top-Tree Gate Carry Constants -/

abbrev HMSG_POS_ODD  : Nat := 31 * 31 * 13                -- 12,493
abbrev HMSG_M1_BASE  : Nat := HMSG_POS_ODD * BGS_N0 * BGS_NL -- 858,793,806
abbrev HMSG_Q1       : Nat := 2 ^ 54 / HMSG_M1_BASE       -- 20,976,395
abbrev HMSG_M1_LIM   : Nat := HMSG_Q1 * HMSG_M1_BASE      -- 18,014,398,098,209,370
abbrev HMSG_NM5      : Nat := BGS_NM ^ 5                  -- 428,232,184,832
abbrev HMSG_Q2       : Nat := 2 ^ 64 / HMSG_NM5           -- 43,076,500
abbrev HMSG_M2_LIM   : Nat := HMSG_Q2 * HMSG_NM5          -- 18,446,743,709,915,648,000
abbrev HMSG_T_MSG    : Nat := 128500
abbrev HMSG_Q_COMB   : Nat := HMSG_Q1 * HMSG_Q2
abbrev HMSG_K_MSG    : Nat := HMSG_Q_COMB / HMSG_T_MSG    -- 7,031,826,297
abbrev HMSG_GATE_LIM : Nat := HMSG_K_MSG * HMSG_T_MSG     -- 903,589,679,164,500
abbrev HMSG_MULT     : Nat := HMSG_K_MSG * HMSG_Q2

abbrev AUTH_TOP_REM_LIM : Nat := (MERKLE_RADIX + HMSG_T_MSG - 1) / HMSG_T_MSG
abbrev AUTH_TOP_HI_RADIX : Nat := 70

theorem hmsg_constants_check :
    HMSG_POS_ODD = 12493 ∧
    HMSG_M1_BASE = 858793806 ∧
    HMSG_Q1 = 20976395 ∧
    HMSG_M1_LIM = 18014398098209370 ∧
    HMSG_NM5 = 428232184832 ∧
    HMSG_Q2 = 43076500 ∧
    HMSG_M2_LIM = 18446743709915648000 ∧
    HMSG_K_MSG = 7031826297 ∧
    HMSG_GATE_LIM = 903589679164500 ∧
    HMSG_M1_LIM < 2 ^ 54 ∧
    HMSG_M2_LIM < 2 ^ 64 ∧
    HMSG_GATE_LIM < HMSG_Q_COMB ∧
    HT_INST = HMSG_POS_ODD * 2 ^ 24 := by
  decide

<<<<<<< ours
/-! ### Wide layout (compact Region 1 omits its first byte) -/
||||||| base
/-! ### 4-Region Wire Layout Constants (`S = 2,832 B`) -/
=======
/-! ### 4-Region Wire Layout Constants (`S = 2,825 B`) -/
>>>>>>> theirs

abbrev N_STEP1          : Nat := 5
abbrev N_CHAINS         : Nat := 129
abbrev N_CHAIN_LIKE     : Nat := 134   -- 5 step1 + 129 regular chains
abbrev N_MERKLE_UNCARRY : Nat := 37    -- 4 BGS top + 9 L0 + 9 L1 + 8 L2 + 7 L3
abbrev N_CARRY_TOTAL    : Nat := 5     -- 1 auth_top_rem + 4 auth0_rem

abbrev REGION0_BYTES    : Nat := 2565  -- (134 + 37) * 15 B
abbrev REGION1_BYTES    : Nat := 65    -- 5 * 13 B
abbrev REGION2_BYTES    : Nat := 28    -- 12 B (r lo96) + 16 B (mid128)
abbrev SMALL_BYTES      : Nat := 167   -- 1,336 bits
abbrev SMALL_DIGITS     : Nat := 181

theorem wire_bytes_sum :
    REGION0_BYTES + REGION1_BYTES + REGION2_BYTES + SMALL_BYTES = WIDE_BYTES := by decide

theorem compact_wire_bytes_sum :
    REGION0_BYTES + (REGION1_BYTES - 1) + REGION2_BYTES + SMALL_BYTES = S_BYTES := by decide

/-- Keygen cost for a hit at trial zero (including the final hash). -/
abbrev KEYGEN_COMPS : Nat := 392639
<<<<<<< ours
/-- Maximum verifier cost, attained on a complete path. -/
abbrev VERIFY_COMPS : Nat := 2322
||||||| base
abbrev VERIFY_COMPS : Nat := 2322
=======
abbrev VERIFY_COMPS : Nat := 2317
>>>>>>> theirs

theorem verify_comps_le_limit : VERIFY_COMPS * 5024 ≤ 4121 * S_BYTES := by decide
theorem verify_comps_allowance :
    VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * S_BYTES /
      VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR = VERIFY_COMPS := by decide

theorem verify_cycle_ceiling : S_BYTES * VERIFICATION_CYCLES_PER_BYTE = 566200 := by decide

theorem keygen_comps_le_budget : KEYGEN_COMPS ≤ BUDGET_KEYGEN := by decide

/-- Secret key halves (`skPrf = sk[0..128)`, `skSeed = sk[128..256)`). -/
def skPrfOf (sk : SecretKey) : BitVec 128 := sk.extractLsb' 0 128
def skSeedOf (sk : SecretKey) : BitVec 128 := sk.extractLsb' 128 128

end ShrincsGolfCandidate.M167_2832
