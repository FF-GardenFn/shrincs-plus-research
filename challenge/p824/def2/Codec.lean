import ShrincsGolfCandidate.M167_2832.Params
import ShrincsGolfCandidate.M167_2832.FracCodec
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Wide staging and canonical compact signature codec (`M167_2832`)

The Wide codec retains the four live regions with the 418-row radices. The
compact codec below it deletes bytes in Wide coordinates; its inverse restores
zeros and divides the staged top field by 256 once. Wide layout:
- **Region 0** (`0..2,565 B`, bits `0..20,520`):
  - `134` chain-like nodes (`5` step1 + `129` regular chains) × 15 B (`lo120`),
  - `37` uncarried Merkle nodes (`4` BGS top + `9+9+8+7` HT auth) × 15 B (`lo120`).
- **Region 1** (`2,565..2,630 B`, bits `20,520..21,040`):
  - `5` carried Merkle remainders (`auth_top_rem`, `auth0_rem[0..3]`) × 13 B (`lo104`).
- **Region 2** (`2,630..2,658 B`, bits `21,040..21,264`):
  - `r` full 96 bits (12 B) + `mid128` (16 B, bit 120 of `chainLike[0..127]`).
- **Region 3** (`2,658..2,825 B`, bits `21,264..22,600`):
  - `SMALL167` (167 B = 1,336 bits), mixed-radix encoding of `181` small digits (`smallRadList`).
-/

namespace ShrincsGolfCandidate.M167_2832

open ShrincsGolf

/-- Internal Wide staging type (2,825 bytes). -/
abbrev Sig := Bytes WIDE_BYTES
/-- External signature type. Its size follows the physical layer selection. -/
abbrev CompactSig := Bytes S_BYTES

/-! ### Bit-level `BitVec` constructor helper -/

def bitVecOfFn : (n : Nat) → (Nat → Bool) → BitVec n
  | 0, _ => 0#0
  | n + 1, f => BitVec.cons (f n) (bitVecOfFn n f)

theorem getLsbD_bitVecOfFn (n : Nat) (f : Nat → Bool) (i : Nat) (hi : i < n) :
    (bitVecOfFn n f).getLsbD i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [bitVecOfFn, BitVec.getLsbD_cons]
    by_cases h : i = n
    · subst h; simp
    · simp [h, ih (by omega)]

private theorem toNat_extractLsb'_zero {n m : Nat} (x : BitVec n) (_hm : m ≤ n) :
    (x.extractLsb' 0 m).toNat = x.toNat % 2 ^ m := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb', Nat.testBit_mod_two_pow]
  by_cases hk : k < m
  · simp [hk, BitVec.testBit_toNat]
  · simp [hk]

/-! ### Structured Signature & Canonical Encodability -/

structure ParsedSig where
  r          : RVal
  rHt        : Fin 4 → Nat
  authTopRem : Nat
  auth0Rem   : Fin 4 → Nat
  step1      : Fin N_STEP1 → Node
  chains     : Fin N_CHAINS → Node
  merkle     : Fin N_MERKLE_UNCARRY → Node
  deriving DecidableEq

/-- Unified accessor over the `134` chain-like nodes (`0..4` step1, `5..133` regular chains). -/
def ParsedSig.chainLike (p : ParsedSig) (i : Fin N_CHAIN_LIKE) : Node :=
  if h : i.val < N_STEP1 then p.step1 ⟨i.val, h⟩
  else p.chains ⟨i.val - N_STEP1, by have := i.isLt; unfold N_STEP1 N_CHAINS N_CHAIN_LIKE at *; omega⟩

/-- Unified accessor over the `5` carried remainders (`0` = `authTopRem`, `1..4` = `auth0Rem`). -/
def ParsedSig.carryRem (p : ParsedSig) (c : Fin N_CARRY_TOTAL) : Nat :=
  if h : c.val = 0 then p.authTopRem
  else p.auth0Rem ⟨c.val - 1, by have := c.isLt; unfold N_CARRY_TOTAL at *; omega⟩

/-- Canonical encodability invariant matching the exact range of `decodeSig`. -/
def Encodable (p : ParsedSig) : Prop :=
  (∀ l : Fin 4, p.rHt l < htMaxCtr l.val) ∧
  p.authTopRem < AUTH_TOP_HI_RADIX * 2 ^ 104 ∧
  (∀ l : Fin 4, p.auth0Rem l < htAuth0HiRadix l.val * 2 ^ 104) ∧
  (∀ i : Fin N_STEP1, InStep1 (p.step1 i)) ∧
  (∀ i : Fin N_CHAINS, InChain (p.chains i)) ∧
  (∀ j : Fin N_MERKLE_UNCARRY, InMerkle (p.merkle j))

/-! ### Top-Tree and HT Layer-0 Carry Stripping / Reconstruction -/

def authTopStrip (nd : Node) : Nat × Nat :=
  (nd.toNat / HMSG_T_MSG, nd.toNat % HMSG_T_MSG)

def authTopReconstruct (rem carry : Nat) : Option Node :=
  let v := rem * HMSG_T_MSG + carry
  if v < MERKLE_RADIX then some (BitVec.ofNat 129 v) else none

def auth0Strip (l : Nat) (nd : Node) : Nat × Nat :=
  (nd.toNat / htCarryT l, nd.toNat % htCarryT l)

def auth0Reconstruct (l rem carry : Nat) : Option Node :=
  let v := rem * htCarryT l + carry
  if v < MERKLE_RADIX then some (BitVec.ofNat 129 v) else none

theorem authTopStrip_rem_lt {nd : Node} (h : InMerkle nd) :
    (authTopStrip nd).1 < AUTH_TOP_HI_RADIX * 2 ^ 104 := by
  unfold authTopStrip InMerkle MERKLE_RADIX HI_A LO_A AUTH_TOP_HI_RADIX HMSG_T_MSG at *
  omega

theorem authTopStrip_carry_lt (nd : Node) : (authTopStrip nd).2 < HMSG_T_MSG :=
  Nat.mod_lt _ (by decide)

theorem authTopReconstruct_strip {nd : Node} (h : InMerkle nd) :
    authTopReconstruct (authTopStrip nd).1 (authTopStrip nd).2 = some nd := by
  unfold authTopReconstruct authTopStrip
  dsimp only
  have hrec : nd.toNat / HMSG_T_MSG * HMSG_T_MSG + nd.toNat % HMSG_T_MSG = nd.toNat := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  unfold InMerkle at h
  rw [hrec, if_pos h]
  congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nd.isLt]

theorem authTopReconstruct_inMerkle {rem carry : Nat} {nd : Node}
    (h : authTopReconstruct rem carry = some nd) : InMerkle nd := by
  unfold authTopReconstruct at h
  dsimp only at h
  split_ifs at h with hlt
  cases h
  unfold InMerkle
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hlt (lt_trans merkleRadix_lt (by decide)))]
  exact hlt

theorem auth0Strip_rem_lt {l : Nat} (hl : l < 4) {nd : Node} (h : InMerkle nd) :
    (auth0Strip l nd).1 < htAuth0HiRadix l * 2 ^ 104 := by
  unfold auth0Strip InMerkle MERKLE_RADIX HI_A LO_A at *
  rcases l with _ | _ | _ | _ | k
  · change nd.toNat / 42681 < 209 * 2 ^ 104; omega
  · change nd.toNat / 42681 < 209 * 2 ^ 104; omega
  · change nd.toNat / 35297 < 253 * 2 ^ 104; omega
  · change nd.toNat / 42681 < 209 * 2 ^ 104; omega
  · omega

theorem auth0Strip_carry_lt (l : Nat) (nd : Node) : (auth0Strip l nd).2 < htCarryT l :=
  Nat.mod_lt _ (htCarryT_pos l)

theorem auth0Reconstruct_strip (l : Nat) {nd : Node} (h : InMerkle nd) :
    auth0Reconstruct l (auth0Strip l nd).1 (auth0Strip l nd).2 = some nd := by
  unfold auth0Reconstruct auth0Strip
  dsimp only
  have hrec : nd.toNat / htCarryT l * htCarryT l + nd.toNat % htCarryT l = nd.toNat := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  unfold InMerkle at h
  rw [hrec, if_pos h]
  congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nd.isLt]

theorem auth0Reconstruct_inMerkle {l rem carry : Nat} {nd : Node}
    (h : auth0Reconstruct l rem carry = some nd) : InMerkle nd := by
  unfold auth0Reconstruct at h
  dsimp only at h
  split_ifs at h with hlt
  cases h
  unfold InMerkle
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hlt (lt_trans merkleRadix_lt (by decide)))]
  exact hlt

/-! ### `SMALL167` 181-Digit Mixed-Radix Table -/

def smallRadList : List Nat :=
  [htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3,
   AUTH_TOP_HI_RADIX,
   htAuth0HiRadix 0, htAuth0HiRadix 1, htAuth0HiRadix 2, htAuth0HiRadix 3,
   64]
  ++ (List.replicate N_STEP1 HI_1
  ++ (List.replicate N_CHAINS HI_A
  ++ List.replicate N_MERKLE_UNCARRY HI_A))

theorem smallRadList_length : smallRadList.length = SMALL_DIGITS := by
  unfold smallRadList
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
    N_STEP1, N_CHAINS, N_MERKLE_UNCARRY, SMALL_DIGITS]

/-- The ten head digits; keep their weight separate from the long replicated tail. -/
private def smallHeadWeight : Nat :=
  680443 * 680443 * 733984 * 2721772 * 111 * 209 * 209 * 253 * 209 * 64

theorem smallRadList_prod_eq :
    smallRadList.prod =
      680443 * 680443 * 733984 * 2721772 * 111 * 209 * 209 * 253 * 209 * 64 *
      146 ^ 5 * 136 ^ 166 := by
  unfold smallRadList
  rw [List.prod_append, List.prod_append, List.prod_append,
    List.prod_replicate, List.prod_replicate, List.prod_replicate]
  change smallHeadWeight * (146 ^ 5 * (136 ^ 129 * 136 ^ 37)) = _
  rw [← Nat.pow_add, ← Nat.mul_assoc]
  exact congrArg (fun n : Nat => smallHeadWeight * 146^5 * 136^n) (by decide : 129+37 = 166)

private theorem tailChunkBound : (136 : Nat)^41 ≤ 6149 * 2^278 := by decide +kernel

private theorem smallMantissaBound :
    smallHeadWeight * 146^5 * 136^2 * 6149^4 < 2^224 := by decide +kernel

private theorem splitTail (a b : Nat) :
    a * b^166 = (a * b^2) * (b^41)^4 := by
  rw [← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add]

private theorem scaleBlock_lt {a b : Nat} (h : a < b) (k n : Nat) :
    a * (2^k)^n < b * (2^k)^n :=
  Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (Nat.two_pow_pos k))

private theorem scaleBlock_eq (a k n width : Nat) (hw : a+k*n = width) :
    2^a * (2^k)^n = (2 : Nat)^width := by
  rw [← Nat.pow_mul, ← Nat.pow_add, hw]

/-- The two closed comparisons above have at most 291 bits. Combine their scale
    factors symbolically; never normalize a 181-digit decoder or a 1336-bit field. -/
theorem smallRadList_prod_lt : smallRadList.prod < 2 ^ (8 * SMALL_BYTES) := by
  rw [smallRadList_prod_eq]
  change smallHeadWeight * 146^5 * 136^166 < _
  rw [splitTail]
  calc
    _ ≤ (smallHeadWeight * 146^5 * 136^2) * (6149 * 2^278)^4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left tailChunkBound 4)
    _ = (smallHeadWeight * 146^5 * 136^2 * 6149^4) * (2^278)^4 := by
      simp only [Nat.mul_pow, Nat.mul_assoc]
    _ < 2^224 * (2^278)^4 :=
      scaleBlock_lt smallMantissaBound 278 4
    _ = 2^(8*SMALL_BYTES) := scaleBlock_eq 224 278 4 (8*SMALL_BYTES) (by decide)

/-! ### Bit-Exact 4-Region Packing & Unpacking (`Sig = BitVec 22600`) -/

abbrev BIT_OFF_R1    : Nat := 8 * REGION0_BYTES                         -- 20520
abbrev BIT_OFF_R2    : Nat := 8 * (REGION0_BYTES + REGION1_BYTES)       -- 21040
abbrev BIT_OFF_MID   : Nat := BIT_OFF_R2 + 96                           -- 21136
abbrev BIT_OFF_SMALL : Nat := BIT_OFF_R2 + 8 * REGION2_BYTES            -- 21264
abbrev SMALL_BITS    : Nat := 8 * SMALL_BYTES                           -- 1336

theorem bit_offsets_total : BIT_OFF_SMALL + SMALL_BITS = 8 * WIDE_BYTES := by decide

/-- Helper for `FracCodec.valid` over append / replicate. -/
private theorem valid_append {rs1 rs2 xs1 xs2 : List Nat}
    (h1 : FracCodec.valid rs1 xs1 = true) (h2 : FracCodec.valid rs2 xs2 = true) :
    FracCodec.valid (rs1 ++ rs2) (xs1 ++ xs2) = true := by
  induction rs1 generalizing xs1 with
  | nil =>
    cases xs1 with
    | nil => exact h2
    | cons _ _ => simp [FracCodec.valid] at h1
  | cons r rs ih =>
    cases xs1 with
    | nil => simp [FracCodec.valid] at h1
    | cons x xs =>
      obtain ⟨hx, hrest⟩ := FracCodec.valid_cons.mp h1
      exact FracCodec.valid_cons.mpr ⟨hx, ih hrest⟩

private theorem valid_replicate_finRange {n rad : Nat} {f : Fin n → Nat} (hf : ∀ i, f i < rad) :
    FracCodec.valid (List.replicate n rad) ((List.finRange n).map f) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.finRange_succ, List.map_cons, List.map_map]
    exact FracCodec.valid_cons.mpr ⟨hf 0, ih (fun i => hf i.succ)⟩

private theorem valid_getD_lt {rs xs : List Nat} (h : FracCodec.valid rs xs = true) :
    ∀ k < rs.length, xs.getD k 0 < rs.getD k 0 := by
  induction rs generalizing xs with
  | nil => intro k hk; simp at hk
  | cons r rs ih =>
    cases xs with
    | nil => simp [FracCodec.valid] at h
    | cons x xs =>
      obtain ⟨hx, hrest⟩ := FracCodec.valid_cons.mp h
      intro k hk
      cases k with
      | zero => exact hx
      | succ k' => exact ih hrest k' (by simpa using hk)

/-- Extract the 181 mixed-radix small digits from a `ParsedSig`. -/
def smallDigitsOf (p : ParsedSig) : List Nat :=
  let mid6 : Nat :=
    ∑ k ∈ Finset.range 6,
      if hk : k < 6 then
        if (p.chains ⟨123 + k, by unfold N_CHAINS; omega⟩).getLsbD 120 then 2 ^ k else 0
      else 0
  let dHead : List Nat :=
    [p.rHt 0, p.rHt 1, p.rHt 2, p.rHt 3,
     p.authTopRem / 2 ^ 104,
     p.auth0Rem 0 / 2 ^ 104, p.auth0Rem 1 / 2 ^ 104, p.auth0Rem 2 / 2 ^ 104, p.auth0Rem 3 / 2 ^ 104,
     mid6]
  let dStep1  := (List.finRange N_STEP1).map (fun i => (p.step1 i).toNat / 2 ^ 121)
  let dChains := (List.finRange N_CHAINS).map (fun i => (p.chains i).toNat / 2 ^ 121)
  let dMerkle := (List.finRange N_MERKLE_UNCARRY).map (fun j => (p.merkle j).toNat / 2 ^ 120)
  dHead ++ (dStep1 ++ (dChains ++ dMerkle))

theorem smallDigitsOf_valid {p : ParsedSig} (hp : Encodable p) :
    FracCodec.valid smallRadList (smallDigitsOf p) = true := by
  obtain ⟨hrHt, hTop, hAuth0, hStep1, hChains, hMerkle⟩ := hp
  have hmid7 :
      (∑ k ∈ Finset.range 6,
        if hk : k < 6 then
          if (p.chains ⟨123 + k, by unfold N_CHAINS; omega⟩).getLsbD 120 then 2 ^ k else 0
        else 0) < 64 := by
    have hsum : (∑ k ∈ Finset.range 6,
        if hk : k < 6 then
          if (p.chains ⟨123 + k, by unfold N_CHAINS; omega⟩).getLsbD 120 then 2 ^ k else 0
        else 0) ≤
        ∑ k ∈ Finset.range 6, 2 ^ k := by
      apply Finset.sum_le_sum; intro k _; split_ifs
      · exact le_rfl
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    have h63 : ∑ k ∈ Finset.range 6, 2 ^ k = 63 := by decide
    omega
  have hHead : FracCodec.valid
      [htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3, AUTH_TOP_HI_RADIX,
       htAuth0HiRadix 0, htAuth0HiRadix 1, htAuth0HiRadix 2, htAuth0HiRadix 3, 64]
      [p.rHt 0, p.rHt 1, p.rHt 2, p.rHt 3, p.authTopRem / 2 ^ 104,
       p.auth0Rem 0 / 2 ^ 104, p.auth0Rem 1 / 2 ^ 104, p.auth0Rem 2 / 2 ^ 104, p.auth0Rem 3 / 2 ^ 104,
       ∑ k ∈ Finset.range 6,
         if hk : k < 6 then
           if (p.chains ⟨123 + k, by unfold N_CHAINS; omega⟩).getLsbD 120 then 2 ^ k else 0
         else 0] = true := by
    refine FracCodec.valid_cons.mpr ⟨hrHt 0,
      FracCodec.valid_cons.mpr ⟨hrHt 1,
      FracCodec.valid_cons.mpr ⟨hrHt 2,
      FracCodec.valid_cons.mpr ⟨hrHt 3,
      FracCodec.valid_cons.mpr ⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 104)).mpr hTop,
      FracCodec.valid_cons.mpr ⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 104)).mpr (hAuth0 0),
      FracCodec.valid_cons.mpr ⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 104)).mpr (hAuth0 1),
      FracCodec.valid_cons.mpr ⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 104)).mpr (hAuth0 2),
      FracCodec.valid_cons.mpr ⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 104)).mpr (hAuth0 3),
      FracCodec.valid_cons.mpr ⟨hmid7, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hS1 := valid_replicate_finRange (n := N_STEP1) (rad := HI_1)
    (f := fun i => (p.step1 i).toNat / 2 ^ 121) (fun i => by
      have h := hStep1 i; unfold InStep1 STEP1_RADIX LO_C at h
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 121)).mpr h)
  have hCh := valid_replicate_finRange (n := N_CHAINS) (rad := HI_A)
    (f := fun i => (p.chains i).toNat / 2 ^ 121) (fun i => by
      have h := hChains i; unfold InChain CHAIN_RADIX LO_C at h
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 121)).mpr h)
  have hMk := valid_replicate_finRange (n := N_MERKLE_UNCARRY) (rad := HI_A)
    (f := fun j => (p.merkle j).toNat / 2 ^ 120) (fun j => by
      have h := hMerkle j; unfold InMerkle MERKLE_RADIX LO_A at h
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 120)).mpr h)
  unfold smallRadList smallDigitsOf
  exact valid_append hHead (valid_append hS1 (valid_append hCh hMk))

/-- Pack a `ParsedSig` into the canonical 2,825-byte (`22,600`-bit) wire signature. -/
def encodeSig (p : ParsedSig) : Sig :=
  let smallVal := FracCodec.encode smallRadList (smallDigitsOf p)
  bitVecOfFn (8 * WIDE_BYTES) fun k =>
    if h0 : k < BIT_OFF_R1 then
      let slot := k / 120
      let bit  := k % 120
      if hs : slot < N_CHAIN_LIKE then
        (p.chainLike ⟨slot, hs⟩).getLsbD bit
      else
        (p.merkle ⟨slot - N_CHAIN_LIKE, by unfold BIT_OFF_R1 REGION0_BYTES N_CHAIN_LIKE N_MERKLE_UNCARRY at *; omega⟩).getLsbD bit
    else if h1 : k < BIT_OFF_R2 then
      let c   := (k - BIT_OFF_R1) / 104
      let bit := (k - BIT_OFF_R1) % 104
      (p.carryRem ⟨c, by dsimp only [c]; unfold BIT_OFF_R1 BIT_OFF_R2 REGION0_BYTES REGION1_BYTES N_CARRY_TOTAL at *; omega⟩).testBit bit
    else if h2 : k < BIT_OFF_MID then
      p.r.getLsbD (k - BIT_OFF_R2)
    else if h3 : k < BIT_OFF_SMALL then
      (p.chainLike ⟨k - BIT_OFF_MID, by unfold BIT_OFF_MID BIT_OFF_SMALL REGION2_BYTES N_CHAIN_LIKE at *; omega⟩).getLsbD 120
    else
      smallVal.testBit (k - BIT_OFF_SMALL)

/-- Helper: reconstruct a 129-bit chain/step1 node from `lo120`, `bit120`, and `hiDig`. -/
def mkChainNode (lo120 : BitVec 120) (bit120 : Bool) (hiDig : Nat) : Node :=
  BitVec.ofNat 129 (lo120.toNat + (if bit120 then 2 ^ 120 else 0) + hiDig * 2 ^ 121)

/-- Helper: reconstruct a 129-bit Merkle node from `lo120` and `hiDig`. -/
def mkMerkleNode (lo120 : BitVec 120) (hiDig : Nat) : Node :=
  BitVec.ofNat 129 (lo120.toNat + hiDig * 2 ^ 120)

/-- Assemble a `ParsedSig` from raw bytes and decoded `SMALL167` digits. -/
def mkDecodedSig (raw : Sig) (digs : List Nat) : ParsedSig :=
  let d (k : Nat) : Nat := digs.getD k 0
  let mid7 := d 9
  let r : RVal := raw.extractLsb' BIT_OFF_R2 96
  let rHt : Fin 4 → Nat := fun l => d l.val
  let carryAt (c : Nat) : Nat :=
    (raw.extractLsb' (BIT_OFF_R1 + 104 * c) 104).toNat + d (4 + c) * 2 ^ 104
  let chainAt (i : Nat) : Node :=
    let lo120 := raw.extractLsb' (120 * i) 120
    let b120  := if i < 128 then raw.getLsbD (BIT_OFF_MID + i) else mid7.testBit (i - 128)
    mkChainNode lo120 b120 (d (10 + i))
  let merkleAt (j : Nat) : Node :=
    let lo120 := raw.extractLsb' (120 * (N_CHAIN_LIKE + j)) 120
    mkMerkleNode lo120 (d (144 + j))
  { r := r
    rHt := rHt
    authTopRem := carryAt 0
    auth0Rem := fun l => carryAt (l.val + 1)
    step1 := fun i => chainAt i.val
    chains := fun i => chainAt (N_STEP1 + i.val)
    merkle := fun j => merkleAt j.val }

/-- Unpack and canonically validate a 2,825-byte wire signature. -/
def decodeSig (raw : Sig) : Option ParsedSig :=
  let smallVal := (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat
  match FracCodec.decodeChecked smallRadList smallVal with
  | none => none
  | some digs => some (mkDecodedSig raw digs)

/-! ### Exact Invertibility Proofs (`decodeSig_encodeSig` and `encodeSig_decodeSig`) -/

private theorem testBit_mid6_sum (b : Fin 6 → Bool) (k : Nat) (hk : k < 6) :
    (∑ j ∈ Finset.range 6, if h : j < 6 then if b ⟨j, h⟩ then 2 ^ j else 0 else 0).testBit k =
    b ⟨k, hk⟩ := by
  have hsum : (∑ j ∈ Finset.range 6, if h : j < 6 then if b ⟨j, h⟩ then 2 ^ j else 0 else 0) =
      (if b 0 then 1 else 0) + (if b 1 then 2 else 0) + (if b 2 then 4 else 0) +
      (if b 3 then 8 else 0) + (if b 4 then 16 else 0) + (if b 5 then 32 else 0) := by
    simp [Finset.sum_range_succ]
  rw [hsum]
  have hcases : ∀ (c0 c1 c2 c3 c4 c5 : Bool) (k : Fin 6),
      ((if c0 then 1 else 0) + (if c1 then 2 else 0) + (if c2 then 4 else 0) +
       (if c3 then 8 else 0) + (if c4 then 16 else 0) + (if c5 then 32 else 0)).testBit k.val =
      match k.val with
      | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | _ => c5 := by
    decide
  have hk' := hcases (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) ⟨k, hk⟩
  rw [hk']
  interval_cases k <;> rfl

private theorem nat_eq_of_testBit_lt {x y n : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : ∀ k < n, x.testBit k = y.testBit k) : x = y := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < n
  · exact h k hk
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem node_reconstruct_chain {nd : Node} (h : nd.toNat < 2 ^ 129) :
    mkChainNode (nd.extractLsb' 0 120) (nd.getLsbD 120) (nd.toNat / 2 ^ 121) = nd := by
  unfold mkChainNode
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  have hlo : (nd.extractLsb' 0 120).toNat = nd.toNat % 2 ^ 120 :=
    toNat_extractLsb'_zero nd (by decide)
  have hb120 : (if nd.getLsbD 120 then 2 ^ 120 else 0) = ((nd.toNat / 2 ^ 120) % 2) * 2 ^ 120 := by
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    have hmod : (nd.toNat / 2 ^ 120) % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h1 : (nd.toNat / 2 ^ 120) % 2 = 1
    · rw [h1]; simp
    · have h0 : (nd.toNat / 2 ^ 120) % 2 = 0 := by omega
      rw [h0]; simp
  have hsum : nd.toNat % 2 ^ 120 + ((nd.toNat / 2 ^ 120) % 2) * 2 ^ 120 + (nd.toNat / 2 ^ 121) * 2 ^ 121 = nd.toNat := by
    have hdiv : nd.toNat / 2 ^ 121 = (nd.toNat / 2 ^ 120) / 2 := by
      rw [Nat.div_div_eq_div_mul]; rfl
    rw [hdiv]
    have h1 := Nat.div_add_mod (nd.toNat / 2 ^ 120) 2
    have h2 := Nat.div_add_mod nd.toNat (2 ^ 120)
    have hpow : (2 ^ 121 : Nat) = 2 * 2 ^ 120 := by decide
    rw [hpow]; omega
  rw [hlo, hb120, hsum, Nat.mod_eq_of_lt h]

private theorem node_reconstruct_merkle (nd : Node) :
    mkMerkleNode (nd.extractLsb' 0 120) (nd.toNat / 2 ^ 120) = nd := by
  unfold mkMerkleNode
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  have hlo : (nd.extractLsb' 0 120).toNat = nd.toNat % 2 ^ 120 :=
    toNat_extractLsb'_zero nd (by decide)
  have hrec : nd.toNat % 2 ^ 120 + (nd.toNat / 2 ^ 120) * 2 ^ 120 = nd.toNat := by
    rw [Nat.mul_comm, Nat.add_comm]; exact Nat.div_add_mod _ _
  rw [hlo, hrec, Nat.mod_eq_of_lt nd.isLt]

private theorem smallDigitsOf_getD_0 (p : ParsedSig) : (smallDigitsOf p).getD 0 0 = p.rHt 0 := rfl
private theorem smallDigitsOf_getD_1 (p : ParsedSig) : (smallDigitsOf p).getD 1 0 = p.rHt 1 := rfl
private theorem smallDigitsOf_getD_2 (p : ParsedSig) : (smallDigitsOf p).getD 2 0 = p.rHt 2 := rfl
private theorem smallDigitsOf_getD_3 (p : ParsedSig) : (smallDigitsOf p).getD 3 0 = p.rHt 3 := rfl
private theorem smallDigitsOf_getD_4 (p : ParsedSig) : (smallDigitsOf p).getD 4 0 = p.authTopRem / 2 ^ 104 := rfl
private theorem smallDigitsOf_getD_5 (p : ParsedSig) : (smallDigitsOf p).getD 5 0 = p.auth0Rem 0 / 2 ^ 104 := rfl
private theorem smallDigitsOf_getD_6 (p : ParsedSig) : (smallDigitsOf p).getD 6 0 = p.auth0Rem 1 / 2 ^ 104 := rfl
private theorem smallDigitsOf_getD_7 (p : ParsedSig) : (smallDigitsOf p).getD 7 0 = p.auth0Rem 2 / 2 ^ 104 := rfl
private theorem smallDigitsOf_getD_8 (p : ParsedSig) : (smallDigitsOf p).getD 8 0 = p.auth0Rem 3 / 2 ^ 104 := rfl
private theorem smallDigitsOf_getD_9 (p : ParsedSig) :
    (smallDigitsOf p).getD 9 0 =
      ∑ k ∈ Finset.range 6,
        if hk : k < 6 then
          if (p.chains ⟨123 + k, by unfold N_CHAINS; omega⟩).getLsbD 120 then 2 ^ k else 0
        else 0 := rfl

private theorem smallDigitsOf_getD_step1 (p : ParsedSig) (i : Fin N_STEP1) :
    (smallDigitsOf p).getD (10 + i.val) 0 = (p.step1 i).toNat / 2 ^ 121 := by
  unfold smallDigitsOf
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, show 10 + i.val - 10 = i.val by omega]
  rw [List.getElem?_append_left (by simp [i.isLt]), List.getElem?_eq_getElem (by simp [i.isLt])]
  simp

private theorem smallDigitsOf_getD_chains (p : ParsedSig) (i : Fin N_CHAINS) :
    (smallDigitsOf p).getD (15 + i.val) 0 = (p.chains i).toNat / 2 ^ 121 := by
  unfold smallDigitsOf
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons, List.length_nil, show 15 + i.val - 10 = 5 + i.val by omega]
  rw [List.getElem?_append_right (by simp [N_STEP1])]
  simp only [List.length_map, List.length_finRange, N_STEP1, show 5 + i.val - 5 = i.val by omega]
  rw [List.getElem?_append_left (by simp [i.isLt]), List.getElem?_eq_getElem (by simp [i.isLt])]
  simp

private theorem smallDigitsOf_getD_merkle (p : ParsedSig) (j : Fin N_MERKLE_UNCARRY) :
    (smallDigitsOf p).getD (144 + j.val) 0 = (p.merkle j).toNat / 2 ^ 120 := by
  unfold smallDigitsOf
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons, List.length_nil, show 144 + j.val - 10 = 134 + j.val by omega]
  rw [List.getElem?_append_right (by simp [N_STEP1]; omega)]
  simp only [List.length_map, List.length_finRange, N_STEP1, show 134 + j.val - 5 = 129 + j.val by omega]
  rw [List.getElem?_append_right (by simp [N_CHAINS])]
  simp only [List.length_map, List.length_finRange, N_CHAINS, show 129 + j.val - 129 = j.val by omega]
  rw [List.getElem?_eq_getElem (by simp [j.isLt])]
  simp

private theorem testBit_add_mul_two_pow (a b m k : Nat) (hk : k < m) :
    (a + b * 2 ^ m).testBit k = a.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hm : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (le_of_lt hk)]
  have h2 : 2 ^ (m - k) = 2 * 2 ^ (m - k - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hdiv : (a + b * 2 ^ m) / 2 ^ k = a / 2 ^ k + b * (2 * 2 ^ (m - k - 1)) := by
    rw [hm, ← Nat.mul_assoc, Nat.mul_comm b, Nat.mul_assoc,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), h2]
  rw [hdiv, Nat.mul_left_comm, Nat.add_mul_mod_self_left]

private theorem decodeSig_of_parts (raw : Sig) (p : ParsedSig)
    (hsmallExt : (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat = FracCodec.encode smallRadList (smallDigitsOf p))
    (hdec : FracCodec.decodeChecked smallRadList (FracCodec.encode smallRadList (smallDigitsOf p)) = some (smallDigitsOf p))
    (hrEq : raw.extractLsb' BIT_OFF_R2 96 = p.r)
    (hcarryExt : ∀ c : Fin N_CARRY_TOTAL, (raw.extractLsb' (BIT_OFF_R1 + 104 * c.val) 104).toNat = p.carryRem c % 2 ^ 104)
    (hchainLo : ∀ i : Fin N_CHAIN_LIKE, raw.extractLsb' (120 * i.val) 120 = (p.chainLike i).extractLsb' 0 120)
    (hmerkleLo : ∀ j : Fin N_MERKLE_UNCARRY, raw.extractLsb' (120 * (N_CHAIN_LIKE + j.val)) 120 = (p.merkle j).extractLsb' 0 120)
    (hchainB120 : ∀ i : Fin N_CHAIN_LIKE,
      (if i.val < 128 then raw.getLsbD (BIT_OFF_MID + i.val)
       else ((smallDigitsOf p).getD 9 0).testBit (i.val - 128)) = (p.chainLike i).getLsbD 120) :
    decodeSig raw = some p := by
  unfold decodeSig
  dsimp only
  rw [hsmallExt, hdec]
  unfold mkDecodedSig
  dsimp only
  apply congrArg some
  have hmk : ∀ (p1 p2 : ParsedSig),
      p1.r = p2.r → p1.rHt = p2.rHt → p1.authTopRem = p2.authTopRem → p1.auth0Rem = p2.auth0Rem →
      p1.step1 = p2.step1 → p1.chains = p2.chains → p1.merkle = p2.merkle → p1 = p2 := by
    rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩ rfl rfl rfl rfl rfl rfl rfl; rfl
  apply hmk
  · exact hrEq
  · funext l; dsimp only; fin_cases l <;> simp [smallDigitsOf]
  · dsimp only
    have hc0 := hcarryExt ⟨0, by decide⟩
    simp only [ParsedSig.carryRem, ↓reduceDIte, Nat.mul_zero, Nat.add_zero] at hc0
    rw [Nat.mul_zero, Nat.add_zero, hc0]
    have hd4 : (smallDigitsOf p).getD 4 0 = p.authTopRem / 2 ^ 104 := by simp [smallDigitsOf]
    rw [hd4, Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
  · funext l; dsimp only
    have hcl := hcarryExt ⟨l.val + 1, by have := l.isLt; unfold N_CARRY_TOTAL; omega⟩
    simp only [ParsedSig.carryRem, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel] at hcl
    rw [hcl]
    have hdl : (smallDigitsOf p).getD (4 + (l.val + 1)) 0 = p.auth0Rem l / 2 ^ 104 := by
      fin_cases l <;> simp [smallDigitsOf]
    rw [hdl, Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
  · funext i; dsimp only
    have hlo := hchainLo ⟨i.val, by have := i.isLt; unfold N_STEP1 N_CHAIN_LIKE at *; omega⟩
    have hb  := hchainB120 ⟨i.val, by have := i.isLt; unfold N_STEP1 N_CHAIN_LIKE at *; omega⟩
    simp only [ParsedSig.chainLike, i.isLt, ↓reduceDIte] at hlo hb
    rw [hlo, hb, smallDigitsOf_getD_step1]
    exact node_reconstruct_chain (p.step1 i).isLt
  · funext i; dsimp only
    have hlo := hchainLo ⟨N_STEP1 + i.val, by have := i.isLt; unfold N_STEP1 N_CHAINS N_CHAIN_LIKE at *; omega⟩
    have hb  := hchainB120 ⟨N_STEP1 + i.val, by have := i.isLt; unfold N_STEP1 N_CHAINS N_CHAIN_LIKE at *; omega⟩
    simp only [ParsedSig.chainLike, show ¬ (N_STEP1 + i.val < N_STEP1) by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left] at hlo hb
    rw [hlo, hb, show 10 + (N_STEP1 + i.val) = 15 + i.val by unfold N_STEP1; omega,
      smallDigitsOf_getD_chains]
    exact node_reconstruct_chain (p.chains i).isLt
  · funext j; dsimp only
    rw [hmerkleLo j, smallDigitsOf_getD_merkle]
    exact node_reconstruct_merkle (p.merkle j)

set_option exponentiation.threshold 2048 in
theorem decodeSig_encodeSig {p : ParsedSig} (hp : Encodable p) :
    decodeSig (encodeSig p) = some p := by
  have hval := smallDigitsOf_valid hp
  have hsmallLt : FracCodec.encode smallRadList (smallDigitsOf p) < 2 ^ SMALL_BITS :=
    lt_trans (FracCodec.encode_lt hval) smallRadList_prod_lt
  have hsmallExt : ((encodeSig p).extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat =
      FracCodec.encode smallRadList (smallDigitsOf p) := by
    apply nat_eq_of_testBit_lt (n := SMALL_BITS) (BitVec.isLt _) hsmallLt
    intro k hk
    rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
    simp only [hk, decide_true, Bool.true_and, encodeSig]
    rw [getLsbD_bitVecOfFn _ _ _ (by unfold BIT_OFF_SMALL SMALL_BITS WIDE_BYTES BIT_OFF_R2 REGION0_BYTES REGION1_BYTES REGION2_BYTES SMALL_BYTES at *; omega)]
    have h0 : ¬ (BIT_OFF_SMALL + k < BIT_OFF_R1) := by unfold BIT_OFF_SMALL BIT_OFF_R1 BIT_OFF_R2 REGION0_BYTES REGION1_BYTES REGION2_BYTES; omega
    have h1 : ¬ (BIT_OFF_SMALL + k < BIT_OFF_R2) := by unfold BIT_OFF_SMALL BIT_OFF_R2 REGION0_BYTES REGION1_BYTES REGION2_BYTES; omega
    have h2 : ¬ (BIT_OFF_SMALL + k < BIT_OFF_MID) := by unfold BIT_OFF_SMALL BIT_OFF_MID BIT_OFF_R2 REGION0_BYTES REGION1_BYTES REGION2_BYTES; omega
    have h3 : ¬ (BIT_OFF_SMALL + k < BIT_OFF_SMALL) := by omega
    simp [h0, h1, h2, h3]
  have hdec := FracCodec.decodeChecked_encode hval
  have hmid6Bit : ∀ (k : Nat) (hk : k < 6),
      ((smallDigitsOf p).getD 9 0).testBit k =
      (p.chains ⟨123 + k, by unfold N_CHAINS; omega⟩).getLsbD 120 := by
    intro k hk
    have hget9 : (smallDigitsOf p).getD 9 0 =
        ∑ j ∈ Finset.range 6, if h : j < 6 then if (p.chains ⟨123 + j, by unfold N_CHAINS; omega⟩).getLsbD 120 then 2 ^ j else 0 else 0 := rfl
    rw [hget9]
    exact testBit_mid6_sum (fun j => (p.chains ⟨123 + j.val, by have := j.isLt; unfold N_CHAINS; omega⟩).getLsbD 120) k hk
  have hrEq : (encodeSig p).extractLsb' BIT_OFF_R2 96 = p.r := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, encodeSig]
    rw [getLsbD_bitVecOfFn _ _ _ (by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES WIDE_BYTES; omega)]
    have h0 : ¬ (BIT_OFF_R2 + k < BIT_OFF_R1) := by unfold BIT_OFF_R2 BIT_OFF_R1 REGION0_BYTES REGION1_BYTES; omega
    have h1 : ¬ (BIT_OFF_R2 + k < BIT_OFF_R2) := by omega
    have h2 : BIT_OFF_R2 + k < BIT_OFF_MID := by unfold BIT_OFF_MID; omega
    simp [h0, h1, h2]
  have hcarryExt : ∀ c : Fin N_CARRY_TOTAL,
      ((encodeSig p).extractLsb' (BIT_OFF_R1 + 104 * c.val) 104).toNat = p.carryRem c % 2 ^ 104 := by
    intro c
    apply nat_eq_of_testBit_lt (n := 104) (BitVec.isLt _) (Nat.mod_lt _ (by decide))
    intro k hk
    rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb', Nat.testBit_mod_two_pow]
    simp only [hk, decide_true, Bool.true_and, encodeSig]
    have hlt2 : BIT_OFF_R1 + 104 * c.val + k < BIT_OFF_R2 := by
      have := c.isLt; unfold BIT_OFF_R1 BIT_OFF_R2 REGION0_BYTES REGION1_BYTES N_CARRY_TOTAL at *; omega
    rw [getLsbD_bitVecOfFn _ _ _ (by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES WIDE_BYTES at *; omega)]
    have h0 : ¬ (BIT_OFF_R1 + 104 * c.val + k < BIT_OFF_R1) := by omega
    have hdiv : (BIT_OFF_R1 + 104 * c.val + k - BIT_OFF_R1) / 104 = c.val := by omega
    have hmod : (BIT_OFF_R1 + 104 * c.val + k - BIT_OFF_R1) % 104 = k := by omega
    simp only [h0, ↓reduceDIte, hlt2, hdiv, hmod]
  have hchainLo : ∀ i : Fin N_CHAIN_LIKE,
      (encodeSig p).extractLsb' (120 * i.val) 120 = (p.chainLike i).extractLsb' 0 120 := by
    intro i; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, Nat.zero_add, encodeSig]
    have h0 : 120 * i.val + k < BIT_OFF_R1 := by
      have := i.isLt; unfold BIT_OFF_R1 REGION0_BYTES N_CHAIN_LIKE at *; omega
    rw [getLsbD_bitVecOfFn _ _ _ (by unfold BIT_OFF_R1 REGION0_BYTES WIDE_BYTES at *; omega)]
    have hdiv : (120 * i.val + k) / 120 = i.val := by omega
    have hmod : (120 * i.val + k) % 120 = k := by omega
    simp only [h0, ↓reduceDIte, hdiv, hmod, i.isLt]
  have hmerkleLo : ∀ j : Fin N_MERKLE_UNCARRY,
      (encodeSig p).extractLsb' (120 * (N_CHAIN_LIKE + j.val)) 120 = (p.merkle j).extractLsb' 0 120 := by
    intro j; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, Nat.zero_add, encodeSig]
    have h0 : 120 * (N_CHAIN_LIKE + j.val) + k < BIT_OFF_R1 := by
      have := j.isLt; unfold BIT_OFF_R1 REGION0_BYTES N_CHAIN_LIKE N_MERKLE_UNCARRY at *; omega
    rw [getLsbD_bitVecOfFn _ _ _ (by unfold BIT_OFF_R1 REGION0_BYTES WIDE_BYTES at *; omega)]
    have hdiv : (120 * (N_CHAIN_LIKE + j.val) + k) / 120 = N_CHAIN_LIKE + j.val := by omega
    have hmod : (120 * (N_CHAIN_LIKE + j.val) + k) % 120 = k := by omega
    have hns : ¬ (N_CHAIN_LIKE + j.val < N_CHAIN_LIKE) := by omega
    simp only [h0, ↓reduceDIte, hdiv, hmod, hns, Nat.add_sub_cancel_left]
  have hchainB120 : ∀ i : Fin N_CHAIN_LIKE,
      (if i.val < 128 then (encodeSig p).getLsbD (BIT_OFF_MID + i.val)
       else ((smallDigitsOf p).getD 9 0).testBit (i.val - 128)) = (p.chainLike i).getLsbD 120 := by
    intro i
    by_cases hi : i.val < 128
    · rw [if_pos hi]; unfold encodeSig
      have h3 : BIT_OFF_MID + i.val < BIT_OFF_SMALL := by
        unfold BIT_OFF_MID BIT_OFF_SMALL BIT_OFF_R2 REGION2_BYTES; omega
      rw [getLsbD_bitVecOfFn _ _ _ (by unfold BIT_OFF_SMALL BIT_OFF_R2 REGION0_BYTES REGION1_BYTES REGION2_BYTES WIDE_BYTES at *; omega)]
      have h0 : ¬ (BIT_OFF_MID + i.val < BIT_OFF_R1) := by unfold BIT_OFF_MID BIT_OFF_R2 BIT_OFF_R1 REGION0_BYTES REGION1_BYTES; omega
      have h1 : ¬ (BIT_OFF_MID + i.val < BIT_OFF_R2) := by unfold BIT_OFF_MID; omega
      have h2 : ¬ (BIT_OFF_MID + i.val < BIT_OFF_MID) := by omega
      simp only [h0, h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left]
    · rw [if_neg hi]
      have hlt6 : i.val - 128 < 6 := by have := i.isLt; unfold N_CHAIN_LIKE at *; omega
      rw [hmid6Bit (i.val - 128) hlt6]
      unfold ParsedSig.chainLike
      rw [dif_neg (by unfold N_STEP1; omega)]
      apply congrArg (fun idx => (p.chains idx).getLsbD 120)
      apply Fin.ext; dsimp only; unfold N_STEP1; omega
  exact decodeSig_of_parts (encodeSig p) p hsmallExt hdec hrEq hcarryExt hchainLo hmerkleLo hchainB120

private theorem smallRadList_getD_step1 (i : Fin N_STEP1) :
    smallRadList.getD (10 + i.val) 0 = HI_1 := by
  unfold smallRadList
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, show 10 + i.val - 10 = i.val by omega]
  rw [List.getElem?_append_left (by simp [i.isLt]), List.getElem?_replicate]
  simp [i.isLt]

private theorem smallRadList_getD_chains (i : Fin N_CHAINS) :
    smallRadList.getD (10 + (N_STEP1 + i.val)) 0 = HI_A := by
  unfold smallRadList
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil]
  rw [List.getElem?_append_right (by simp [N_STEP1])]
  simp only [List.length_replicate, N_STEP1, show 10 + (5 + i.val) - 10 - 5 = i.val by omega]
  rw [List.getElem?_append_left (by simp [i.isLt]), List.getElem?_replicate]
  simp [i.isLt]

private theorem smallRadList_getD_merkle (j : Fin N_MERKLE_UNCARRY) :
    smallRadList.getD (144 + j.val) 0 = HI_A := by
  unfold smallRadList
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons, List.length_nil]
  rw [List.getElem?_append_right (by simp [N_STEP1]; omega)]
  simp only [List.length_replicate, N_STEP1]
  rw [List.getElem?_append_right (by simp [N_CHAINS]; omega)]
  simp only [List.length_replicate, N_CHAINS, show 144 + j.val - 10 - 5 - 129 = j.val by omega]
  rw [List.getElem?_replicate]
  simp [j.isLt]

theorem decodeSig_encodable {raw : Sig} {p : ParsedSig}
    (h : decodeSig raw = some p) : Encodable p := by
  unfold decodeSig at h
  dsimp only at h
  cases hd : FracCodec.decodeChecked smallRadList (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat with
  | none => rw [hd] at h; cases h
  | some digs =>
    rw [hd] at h; cases h
    unfold Encodable mkDecodedSig; dsimp only
    have hval := (FracCodec.encode_of_decodeChecked hd).2
    have hltAt : ∀ (k : Nat) (hk : k < SMALL_DIGITS),
        digs.getD k 0 < smallRadList.getD k 0 := by
      intro k hk
      exact valid_getD_lt hval k (by rw [smallRadList_length]; exact hk)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l; fin_cases l <;> exact hltAt _ (by decide)
    · have hd4 : digs.getD 4 0 < AUTH_TOP_HI_RADIX := hltAt 4 (by decide)
      have hlo : (raw.extractLsb' (BIT_OFF_R1 + 104 * 0) 104).toNat < 2 ^ 104 := (raw.extractLsb' _ 104).isLt
      have h1 : digs.getD 4 0 * 2 ^ 104 + 2 ^ 104 ≤ AUTH_TOP_HI_RADIX * 2 ^ 104 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hd4
      linarith
    · intro l
      have hdl : digs.getD (4 + (l.val + 1)) 0 < htAuth0HiRadix l.val := by
        fin_cases l <;> exact hltAt _ (by decide)
      have hlo : (raw.extractLsb' (BIT_OFF_R1 + 104 * (l.val + 1)) 104).toNat < 2 ^ 104 := (raw.extractLsb' _ 104).isLt
      have h1 : digs.getD (4 + (l.val + 1)) 0 * 2 ^ 104 + 2 ^ 104 ≤ htAuth0HiRadix l.val * 2 ^ 104 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hdl
      linarith
    · intro i
      have hdi : digs.getD (10 + i.val) 0 < HI_1 := by
        have hlt := hltAt (10 + i.val) (by have := i.isLt; unfold N_STEP1 SMALL_DIGITS at *; omega)
        rwa [smallRadList_getD_step1 i] at hlt
      unfold InStep1 mkChainNode STEP1_RADIX LO_C
      rw [BitVec.toNat_ofNat]
      have hlo : (raw.extractLsb' (120 * i.val) 120).toNat < 2 ^ 120 := (raw.extractLsb' _ 120).isLt
      have h1 : digs.getD (10 + i.val) 0 * 2 ^ 121 + 2 ^ 121 ≤ HI_1 * 2 ^ 121 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hdi
      have h2 : HI_1 * 2 ^ 121 < 2 ^ 129 := step1Radix_lt
      have hb : (if (if i.val < 128 then raw.getLsbD (BIT_OFF_MID + i.val) else (digs.getD 9 0).testBit (i.val - 128)) then 2 ^ 120 else 0) ≤ 2 ^ 120 := by
        split_ifs <;> simp
      have hpow : (2 ^ 120 : Nat) + 2 ^ 120 = 2 ^ 121 := by ring
      have hbound : (raw.extractLsb' (120 * i.val) 120).toNat +
          (if (if i.val < 128 then raw.getLsbD (BIT_OFF_MID + i.val) else (digs.getD 9 0).testBit (i.val - 128)) then 2 ^ 120 else 0) +
          digs.getD (10 + i.val) 0 * 2 ^ 121 < HI_1 * 2 ^ 121 := by linarith
      rw [Nat.mod_eq_of_lt (lt_trans hbound h2)]; exact hbound
    · intro i
      have hdi : digs.getD (10 + (N_STEP1 + i.val)) 0 < HI_A := by
        have hlt := hltAt (10 + (N_STEP1 + i.val)) (by have := i.isLt; unfold N_STEP1 N_CHAINS SMALL_DIGITS at *; omega)
        rwa [smallRadList_getD_chains i] at hlt
      unfold InChain mkChainNode CHAIN_RADIX LO_C
      rw [BitVec.toNat_ofNat]
      have hlo : (raw.extractLsb' (120 * (N_STEP1 + i.val)) 120).toNat < 2 ^ 120 := (raw.extractLsb' _ 120).isLt
      have h1 : digs.getD (10 + (N_STEP1 + i.val)) 0 * 2 ^ 121 + 2 ^ 121 ≤ HI_A * 2 ^ 121 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hdi
      have h2 : HI_A * 2 ^ 121 < 2 ^ 129 := chainRadix_lt
      have hb : (if (if N_STEP1 + i.val < 128 then raw.getLsbD (BIT_OFF_MID + (N_STEP1 + i.val)) else (digs.getD 9 0).testBit (N_STEP1 + i.val - 128)) then 2 ^ 120 else 0) ≤ 2 ^ 120 := by
        split_ifs <;> simp
      have hpow : (2 ^ 120 : Nat) + 2 ^ 120 = 2 ^ 121 := by ring
      have hbound : (raw.extractLsb' (120 * (N_STEP1 + i.val)) 120).toNat +
          (if (if N_STEP1 + i.val < 128 then raw.getLsbD (BIT_OFF_MID + (N_STEP1 + i.val)) else (digs.getD 9 0).testBit (N_STEP1 + i.val - 128)) then 2 ^ 120 else 0) +
          digs.getD (10 + (N_STEP1 + i.val)) 0 * 2 ^ 121 < HI_A * 2 ^ 121 := by linarith
      rw [Nat.mod_eq_of_lt (lt_trans hbound h2)]; exact hbound
    · intro j
      have hdj : digs.getD (144 + j.val) 0 < HI_A := by
        have hlt := hltAt (144 + j.val) (by have := j.isLt; unfold N_MERKLE_UNCARRY SMALL_DIGITS at *; omega)
        rwa [smallRadList_getD_merkle j] at hlt
      unfold InMerkle mkMerkleNode MERKLE_RADIX LO_A
      rw [BitVec.toNat_ofNat]
      have hlo := (raw.extractLsb' (120 * (N_CHAIN_LIKE + j.val)) 120).isLt
      have h1 : (digs.getD (144 + j.val) 0 + 1) * 2 ^ 120 ≤ HI_A * 2 ^ 120 := Nat.mul_le_mul_right _ hdj
      have h2 : HI_A * 2 ^ 120 < 2 ^ 129 := lt_trans merkleRadix_lt (by decide)
      have hbound : (raw.extractLsb' (120 * (N_CHAIN_LIKE + j.val)) 120).toNat +
          digs.getD (144 + j.val) 0 * 2 ^ 120 < HI_A * 2 ^ 120 := by omega
      rw [Nat.mod_eq_of_lt (lt_trans hbound h2)]; exact hbound

private theorem mkChainNode_getLsbD_lo (lo : BitVec 120) (b : Bool) (hi : Nat)
    (bit : Nat) (hbit : bit < 120) :
    (mkChainNode lo b hi).getLsbD bit = lo.getLsbD bit := by
  unfold mkChainNode; rw [BitVec.getLsbD_ofNat]
  simp only [show bit < 129 by omega, decide_true, Bool.true_and]
  have hrew : lo.toNat + (if b then 2 ^ 120 else 0) + hi * 2 ^ 121 =
      lo.toNat + ((if b then 1 else 0) + 2 * hi) * 2 ^ 120 := by cases b <;> simp <;> ring
  rw [hrew, testBit_add_mul_two_pow _ _ 120 bit hbit, BitVec.testBit_toNat]

private theorem mkChainNode_getLsbD_120 (lo : BitVec 120) (b : Bool) (hi : Nat) :
    (mkChainNode lo b hi).getLsbD 120 = b := by
  unfold mkChainNode; rw [BitVec.getLsbD_ofNat]
  simp only [show (120 : Nat) < 129 by decide, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
  have hlo := lo.isLt
  have h2 : (2 ^ 121 : Nat) = 2 * 2 ^ 120 := by decide
  rw [h2]; cases b <;> simp <;> omega

private theorem mkChainNode_toNat_div (lo : BitVec 120) (b : Bool) (hi : Nat)
    (hhi : hi * 2 ^ 121 + 2 ^ 121 ≤ 2 ^ 129) :
    (mkChainNode lo b hi).toNat / 2 ^ 121 = hi := by
  unfold mkChainNode; rw [BitVec.toNat_ofNat]
  have hlo := lo.isLt
  have htot : lo.toNat + (if b then 2 ^ 120 else 0) + hi * 2 ^ 121 < 2 ^ 129 := by split_ifs <;> omega
  rw [Nat.mod_eq_of_lt htot]; split_ifs <;> omega

private theorem mkMerkleNode_getLsbD_lo (lo : BitVec 120) (hi : Nat)
    (bit : Nat) (hbit : bit < 120) :
    (mkMerkleNode lo hi).getLsbD bit = lo.getLsbD bit := by
  unfold mkMerkleNode; rw [BitVec.getLsbD_ofNat]
  simp only [show bit < 129 by omega, decide_true, Bool.true_and]
  rw [testBit_add_mul_two_pow _ _ 120 bit hbit, BitVec.testBit_toNat]

private theorem mkMerkleNode_toNat_div (lo : BitVec 120) (hi : Nat)
    (hhi : hi * 2 ^ 120 + 2 ^ 120 ≤ 2 ^ 129) :
    (mkMerkleNode lo hi).toNat / 2 ^ 120 = hi := by
  unfold mkMerkleNode; rw [BitVec.toNat_ofNat]
  have hlo := lo.isLt
  have htot : lo.toNat + hi * 2 ^ 120 < 2 ^ 129 := by omega
  rw [Nat.mod_eq_of_lt htot]; omega

private theorem smallDigitsOf_mkDecodedSig (raw : Sig) (digs : List Nat)
    (hlen : digs.length = SMALL_DIGITS)
    (hmid7Lt : digs.getD 9 0 < 64)
    (hhiS1 : ∀ i : Fin N_STEP1, digs.getD (10 + i.val) 0 * 2 ^ 121 + 2 ^ 121 ≤ 2 ^ 129)
    (hhiCh : ∀ i : Fin N_CHAINS, digs.getD (10 + (N_STEP1 + i.val)) 0 * 2 ^ 121 + 2 ^ 121 ≤ 2 ^ 129)
    (hhiMk : ∀ j : Fin N_MERKLE_UNCARRY, digs.getD (144 + j.val) 0 * 2 ^ 120 + 2 ^ 120 ≤ 2 ^ 129) :
    smallDigitsOf (mkDecodedSig raw digs) = digs := by
  have hlen1 : (smallDigitsOf (mkDecodedSig raw digs)).length = SMALL_DIGITS := by
    unfold smallDigitsOf
    simp only [List.length_append, List.length_map, List.length_finRange, List.length_cons,
      List.length_nil, N_STEP1, N_CHAINS, N_MERKLE_UNCARRY, SMALL_DIGITS]
  apply List.ext_getElem (hlen1.trans hlen.symm)
  intro k hk1 hk2
  have hgetL : (smallDigitsOf (mkDecodedSig raw digs))[k] = (smallDigitsOf (mkDecodedSig raw digs)).getD k 0 :=
    (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1]; rfl : (smallDigitsOf (mkDecodedSig raw digs)).getD k 0 = _).symm
  have hgetR : digs[k] = digs.getD k 0 :=
    (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]; rfl : digs.getD k 0 = _).symm
  refine hgetL.trans (Eq.trans ?_ hgetR.symm)
  by_cases h10 : k < 10
  · interval_cases k
    · rw [smallDigitsOf_getD_0]; rfl
    · rw [smallDigitsOf_getD_1]; rfl
    · rw [smallDigitsOf_getD_2]; rfl
    · rw [smallDigitsOf_getD_3]; rfl
    · rw [smallDigitsOf_getD_4]; unfold mkDecodedSig; dsimp only
      have hlo := (raw.extractLsb' (BIT_OFF_R1 + 104 * 0) 104).isLt
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add]
    · rw [smallDigitsOf_getD_5]; unfold mkDecodedSig; dsimp only
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (raw.extractLsb' _ 104).isLt, Nat.zero_add]; rfl
    · rw [smallDigitsOf_getD_6]; unfold mkDecodedSig; dsimp only
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (raw.extractLsb' _ 104).isLt, Nat.zero_add]; rfl
    · rw [smallDigitsOf_getD_7]; unfold mkDecodedSig; dsimp only
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (raw.extractLsb' _ 104).isLt, Nat.zero_add]; rfl
    · rw [smallDigitsOf_getD_8]; unfold mkDecodedSig; dsimp only
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (raw.extractLsb' _ 104).isLt, Nat.zero_add]; rfl
    · have hget9 : (smallDigitsOf (mkDecodedSig raw digs)).getD 9 0 =
          ∑ j ∈ Finset.range 6, if h : j < 6 then if (digs.getD 9 0).testBit j then 2 ^ j else 0 else 0 := by
        rw [smallDigitsOf_getD_9]
        apply Finset.sum_congr rfl; intro j hj
        have hj6 : j < 6 := Finset.mem_range.mp hj
        rw [dif_pos hj6, dif_pos hj6]
        have hge : ¬ (N_STEP1 + (123 + j) < 128) := by unfold N_STEP1; omega
        have hb : ((mkDecodedSig raw digs).chains ⟨123 + j, by unfold N_CHAINS; omega⟩).getLsbD 120 =
            (digs.getD 9 0).testBit j := by
          unfold mkDecodedSig; dsimp only
          rw [mkChainNode_getLsbD_120, if_neg hge, show N_STEP1 + (123 + j) - 128 = j by unfold N_STEP1; omega]
        rw [hb]
      rw [hget9]
      apply nat_eq_of_testBit_lt (n := 6) _ hmid7Lt
      · intro b hb
        exact testBit_mid6_sum (fun j => (digs.getD 9 0).testBit j.val) b hb
      · have hsum : (∑ j ∈ Finset.range 6, if h : j < 6 then if (digs.getD 9 0).testBit j then 2 ^ j else 0 else 0) ≤
            ∑ j ∈ Finset.range 6, 2 ^ j := by
          apply Finset.sum_le_sum; intro j _; split_ifs
          · exact le_rfl
          · exact Nat.zero_le _
          · exact Nat.zero_le _
        have h63 : ∑ j ∈ Finset.range 6, 2 ^ j = 63 := by decide
        exact Nat.lt_of_le_of_lt (hsum.trans_eq h63) (by decide)
  · by_cases h15 : k < 15
    · have hi : k - 10 < N_STEP1 := by unfold N_STEP1; omega
      rw [show k = 10 + (k - 10) by omega, smallDigitsOf_getD_step1 _ ⟨k - 10, hi⟩]
      unfold mkDecodedSig; dsimp only
      exact mkChainNode_toNat_div _ _ _ (hhiS1 ⟨k - 10, hi⟩)
    · by_cases h144 : k < 144
      · have hi : k - 15 < N_CHAINS := by unfold N_CHAINS; omega
        rw [show k = 15 + (k - 15) by omega, smallDigitsOf_getD_chains _ ⟨k - 15, hi⟩]
        unfold mkDecodedSig; dsimp only
        exact (mkChainNode_toNat_div _ _ _ (hhiCh ⟨k - 15, hi⟩)).trans
          (congrArg (fun idx => digs.getD idx 0) (by change 10 + (5 + (k - 15)) = 15 + (k - 15); omega))
      · have hj : k - 144 < N_MERKLE_UNCARRY := by
          have hk' : k < 181 := by unfold SMALL_DIGITS at hlen; omega
          change k - 144 < 37; omega
        rw [show k = 144 + (k - 144) by omega, smallDigitsOf_getD_merkle _ ⟨k - 144, hj⟩]
        unfold mkDecodedSig; dsimp only
        exact mkMerkleNode_toNat_div _ _ (hhiMk ⟨k - 144, hj⟩)

private theorem encodeSig_mkDecodedSig (raw : Sig) (digs : List Nat)
    (hencEq : FracCodec.encode smallRadList digs = (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat)
    (hdigsEq : smallDigitsOf (mkDecodedSig raw digs) = digs) :
    encodeSig (mkDecodedSig raw digs) = raw := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  unfold encodeSig
  rw [getLsbD_bitVecOfFn _ _ k hk]
  by_cases h0 : k < BIT_OFF_R1
  · rw [dif_pos h0]
    let slot := k / 120; let bit := k % 120
    have hbit : bit < 120 := Nat.mod_lt _ (by decide)
    have hkRec : 120 * slot + bit = k := by omega
    by_cases hs : slot < N_CHAIN_LIKE
    · rw [dif_pos hs]
      unfold ParsedSig.chainLike
      by_cases h5 : slot < N_STEP1
      · rw [dif_pos h5]; unfold mkDecodedSig; dsimp only
        rw [mkChainNode_getLsbD_lo _ _ _ bit hbit, BitVec.getLsbD_extractLsb']
        simp only [hbit, decide_true, Bool.true_and]; exact congrArg raw.getLsbD hkRec
      · rw [dif_neg h5]; unfold mkDecodedSig; dsimp only
        have hadd : N_STEP1 + (slot - N_STEP1) = slot := by
          have h5' : ¬ (slot < 5) := h5; change 5 + (slot - 5) = slot; omega
        rw [mkChainNode_getLsbD_lo _ _ _ bit hbit, BitVec.getLsbD_extractLsb']
        simp only [hbit, decide_true, Bool.true_and]
        exact congrArg raw.getLsbD (by change 120 * (N_STEP1 + (slot - N_STEP1)) + bit = k; rw [hadd]; exact hkRec)
    · rw [dif_neg hs]; unfold mkDecodedSig; dsimp only
      have hadd : N_CHAIN_LIKE + (slot - N_CHAIN_LIKE) = slot := by
        have hs' : ¬ (slot < 134) := hs; change 134 + (slot - 134) = slot; omega
      rw [mkMerkleNode_getLsbD_lo _ _ bit hbit, BitVec.getLsbD_extractLsb']
      simp only [hbit, decide_true, Bool.true_and]
      exact congrArg raw.getLsbD (by change 120 * (N_CHAIN_LIKE + (slot - N_CHAIN_LIKE)) + bit = k; rw [hadd]; exact hkRec)
  · rw [dif_neg h0]
    by_cases h1 : k < BIT_OFF_R2
    · rw [dif_pos h1]
      let c := (k - BIT_OFF_R1) / 104; let bit := (k - BIT_OFF_R1) % 104
      have hbit : bit < 104 := Nat.mod_lt _ (by decide)
      have hkc : BIT_OFF_R1 + 104 * c + bit = k := by dsimp only [c, bit]; omega
      have htest : ∀ (lo : BitVec 104) (hi : Nat), (lo.toNat + hi * 2 ^ 104).testBit bit = lo.getLsbD bit := by
        intro lo hi; rw [testBit_add_mul_two_pow _ _ 104 bit hbit, BitVec.testBit_toNat]
      unfold ParsedSig.carryRem; dsimp only
      by_cases hc0 : (k - BIT_OFF_R1) / 104 = 0
      · rw [dif_pos hc0]; unfold mkDecodedSig; dsimp only
        rw [htest, BitVec.getLsbD_extractLsb']
        simp only [hbit, decide_true, Bool.true_and]
        exact congrArg raw.getLsbD (by have : c = 0 := hc0; rw [← this]; exact hkc)
      · rw [dif_neg hc0]; unfold mkDecodedSig; dsimp only
        have hsub : (k - BIT_OFF_R1) / 104 - 1 + 1 = c := by dsimp only [c]; omega
        rw [hsub, htest, BitVec.getLsbD_extractLsb']
        simp only [hbit, decide_true, Bool.true_and]; exact congrArg raw.getLsbD hkc
    · rw [dif_neg h1]
      by_cases h2 : k < BIT_OFF_MID
      · rw [dif_pos h2]; unfold mkDecodedSig; dsimp only
        have hbit : k - BIT_OFF_R2 < 96 := by
          have h1' : ¬ (k < 21040) := h1; have h2' : k < 21136 := h2; change k - 21040 < 96; omega
        rw [BitVec.getLsbD_extractLsb']
        simp only [hbit, decide_true, Bool.true_and]
        exact congrArg raw.getLsbD (by have h1' : ¬ (k < 21040) := h1; change 21040 + (k - 21040) = k; omega)
      · rw [dif_neg h2]
        by_cases h3 : k < BIT_OFF_SMALL
        · rw [dif_pos h3]
          have hidx128 : k - BIT_OFF_MID < 128 := by
            have h2' : ¬ (k < 21136) := h2; have h3' : k < 21264 := h3; change k - 21136 < 128; omega
          unfold ParsedSig.chainLike
          by_cases h5 : k - BIT_OFF_MID < N_STEP1
          · rw [dif_pos h5]; unfold mkDecodedSig; dsimp only
            rw [mkChainNode_getLsbD_120, if_pos hidx128]
            exact congrArg raw.getLsbD (Nat.add_sub_of_le (Nat.le_of_not_lt h2))
          · rw [dif_neg h5]; unfold mkDecodedSig; dsimp only
            have hadd : N_STEP1 + (k - BIT_OFF_MID - N_STEP1) = k - BIT_OFF_MID :=
              Nat.add_sub_of_le (Nat.le_of_not_lt h5)
            rw [mkChainNode_getLsbD_120, hadd, if_pos hidx128]
            exact congrArg raw.getLsbD (Nat.add_sub_of_le (Nat.le_of_not_lt h2))
        · rw [dif_neg h3, hdigsEq, hencEq]
          rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
          have hbit : k - BIT_OFF_SMALL < SMALL_BITS := by
            have hk' : k < 22600 := hk; have h3' : ¬ (k < 21264) := h3; change k - 21264 < 1336; omega
          simp only [hbit, decide_true, Bool.true_and]
          exact congrArg raw.getLsbD (by have h3' : ¬ (k < 21264) := h3; change 21264 + (k - 21264) = k; omega)

theorem encodeSig_decodeSig {raw : Sig} {p : ParsedSig}
    (h : decodeSig raw = some p) : encodeSig p = raw := by
  unfold decodeSig at h; dsimp only at h
  cases hd : FracCodec.decodeChecked smallRadList (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat with
  | none => rw [hd] at h; cases h
  | some digs =>
    rw [hd] at h; cases h
    obtain ⟨hencEq, hval⟩ := FracCodec.encode_of_decodeChecked hd
    have hlen : digs.length = SMALL_DIGITS := by rw [FracCodec.valid_length hval, smallRadList_length]
    have hltAt : ∀ (k : Nat), k < SMALL_DIGITS → digs.getD k 0 < smallRadList.getD k 0 :=
      fun k hk => valid_getD_lt hval k (by rw [smallRadList_length]; exact hk)
    have hmid7Lt : digs.getD 9 0 < 64 := hltAt 9 (by decide)
    have hhiS1 : ∀ i : Fin N_STEP1, digs.getD (10 + i.val) 0 * 2 ^ 121 + 2 ^ 121 ≤ 2 ^ 129 := by
      intro i
      have hdi : digs.getD (10 + i.val) 0 < HI_1 := by
        have hlt := hltAt (10 + i.val) (by have := i.isLt; unfold N_STEP1 SMALL_DIGITS at *; omega)
        rwa [smallRadList_getD_step1 i] at hlt
      have h1 : (digs.getD (10 + i.val) 0 + 1) * 2 ^ 121 ≤ HI_1 * 2 ^ 121 := Nat.mul_le_mul_right _ hdi
      have h2 := step1Radix_lt; unfold STEP1_RADIX LO_C at h2; omega
    have hhiCh : ∀ i : Fin N_CHAINS, digs.getD (10 + (N_STEP1 + i.val)) 0 * 2 ^ 121 + 2 ^ 121 ≤ 2 ^ 129 := by
      intro i
      have hdi : digs.getD (10 + (N_STEP1 + i.val)) 0 < HI_A := by
        have hlt := hltAt (10 + (N_STEP1 + i.val)) (by have := i.isLt; unfold N_STEP1 N_CHAINS SMALL_DIGITS at *; omega)
        rwa [smallRadList_getD_chains i] at hlt
      have h1 : (digs.getD (10 + (N_STEP1 + i.val)) 0 + 1) * 2 ^ 121 ≤ HI_A * 2 ^ 121 := Nat.mul_le_mul_right _ hdi
      have h2 := chainRadix_lt; unfold CHAIN_RADIX LO_C at h2; omega
    have hhiMk : ∀ j : Fin N_MERKLE_UNCARRY, digs.getD (144 + j.val) 0 * 2 ^ 120 + 2 ^ 120 ≤ 2 ^ 129 := by
      intro j
      have hdj : digs.getD (144 + j.val) 0 < HI_A := by
        have hlt := hltAt (144 + j.val) (by have := j.isLt; unfold N_MERKLE_UNCARRY SMALL_DIGITS at *; omega)
        rwa [smallRadList_getD_merkle j] at hlt
      have h1 : (digs.getD (144 + j.val) 0 + 1) * 2 ^ 120 ≤ HI_A * 2 ^ 120 := Nat.mul_le_mul_right _ hdj
      have h2 := merkleRadix_lt; unfold MERKLE_RADIX LO_A at h2; omega
    exact encodeSig_mkDecodedSig raw digs hencEq
      (smallDigitsOf_mkDecodedSig raw digs hlen hmid7Lt hhiS1 hhiCh hhiMk)

/-! ### Simultaneous removal of bytes in Wide coordinates

To find a compact byte's Wide source, cross the holes in ascending order.
The partial inverse crosses them in reverse order. Both maps operate on byte
indices; the low three bits of a bit address are carried through unchanged. -/

private def skipByte (h b : Nat) := if b < h then b else b + 1
private def unskipByte (h b : Nat) : Option Nat :=
  if b = h then none else some (if b < h then b else b - 1)

private def liftByte : List Nat → Nat → Nat
  | [], b => b
  | h :: hs, b => liftByte hs (skipByte h b)

private def lowerByte : List Nat → Nat → Option Nat
  | [], b => some b
  | h :: hs, b => (lowerByte hs b).bind (unskipByte h)

private theorem unskip_skip (h b : Nat) : unskipByte h (skipByte h b) = some b := by
  unfold unskipByte skipByte
  split <;> rename_i hb <;> simp [hb, show b < h → b ≠ h by omega,
    show ¬b < h → b + 1 ≠ h by omega, show ¬b < h → ¬b + 1 < h by omega]

private theorem skip_unskip {h b c : Nat} (hc : unskipByte h b = some c) : skipByte h c = b := by
  unfold unskipByte at hc
  split at hc
  · cases hc
  · split at hc <;> cases hc <;> unfold skipByte <;> split <;> omega

private theorem lower_lift (hs : List Nat) (b : Nat) : lowerByte hs (liftByte hs b) = some b := by
  induction hs generalizing b with
  | nil => rfl
  | cons h hs ih => rw [liftByte, lowerByte, ih, Option.bind_some, unskip_skip]

private theorem lift_lower {hs : List Nat} {b c : Nat} (hc : lowerByte hs b = some c) :
    liftByte hs c = b := by
  induction hs generalizing c with
  | nil => exact Option.some.inj hc.symm
  | cons h hs ih =>
    obtain ⟨a, ha, hac⟩ := Option.bind_eq_some_iff.mp hc
    rw [liftByte, skip_unskip hac, ih ha]

private theorem lift_before (hs : List Nat) (b : Nat) (hb : ∀ h ∈ hs, b < h) :
    liftByte hs b = b := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    rw [liftByte, skipByte, if_pos (hb h (by simp))]
    exact ih (fun j hj => hb j (by simp [hj]))

private theorem lower_none {hs : List Nat} (hsort : hs.Pairwise (· < ·)) (b : Nat) :
    lowerByte hs b = none ↔ b ∈ hs := by
  induction hs with
  | nil => simp [lowerByte]
  | cons h hs ih =>
    obtain ⟨hh, ht⟩ := List.pairwise_cons.mp hsort
    have fixh := lift_before hs h hh
    rw [lowerByte, List.mem_cons]
    cases ha : lowerByte hs b with
    | none => simp [(ih ht).mp ha]
    | some a =>
      have hm : b ∉ hs := fun hmem => by rw [(ih ht).mpr hmem] at ha; cases ha
      have eq : a = h ↔ b = h := by
        constructor
        · rintro rfl; exact (lift_lower ha).symm.trans fixh
        · rintro rfl
          have hz := lower_lift hs b
          rw [fixh, ha] at hz
          exact Option.some.inj hz
      simp only [Option.bind_some, hm, or_false, unskipByte]
      by_cases he : a = h
      · simp [he, eq.mp he]
      · have hb : b ≠ h := fun e => he (eq.mpr e)
        simp [he, hb]

private theorem lift_mono (hs : List Nat) {a b : Nat} (hab : a ≤ b) :
    liftByte hs a ≤ liftByte hs b := by
  induction hs generalizing a b with
  | nil => exact hab
  | cons h hs ih =>
    apply ih (a := skipByte h a) (b := skipByte h b)
    unfold skipByte
    split <;> split <;> omega

private theorem lift_lt (hs : List Nat) {a b : Nat} (hab : a < b) :
    liftByte hs a < liftByte hs b := by
  have hle := lift_mono hs (Nat.le_of_lt hab)
  have hne : liftByte hs a ≠ liftByte hs b := by
    intro heq
    have e := congrArg (lowerByte hs) heq
    rw [lower_lift, lower_lift] at e
    exact (Nat.ne_of_lt hab) (Option.some.inj e)
  omega

private theorem holes_sorted : wideHoles.Pairwise (· < ·) := by decide
private theorem lift_end : liftByte wideHoles S_BYTES = WIDE_BYTES := by decide

def compactWide (s : Sig) : CompactSig :=
  bitVecOfFn (8 * S_BYTES) (fun k => s.getLsbD (8 * liftByte wideHoles (k / 8) + k % 8))

def expandWide (s : CompactSig) : Sig :=
  bitVecOfFn (8 * WIDE_BYTES) fun k =>
    match lowerByte wideHoles (k / 8) with
    | none => false
    | some b => s.getLsbD (8 * b + k % 8)

private theorem compact_bit (s : Sig) {b i : Nat} (hb : b < S_BYTES) (hi : i < 8) :
    (compactWide s).getLsbD (8*b+i) = s.getLsbD (8*liftByte wideHoles b+i) := by
  unfold compactWide
  rw [getLsbD_bitVecOfFn _ _ _ (by omega), show (8*b+i)/8 = b by omega,
    show (8*b+i)%8 = i by omega]

private theorem expand_bit (s : CompactSig) {b i : Nat} (hb : b < WIDE_BYTES) (hi : i < 8) :
    (expandWide s).getLsbD (8*b+i) =
      match lowerByte wideHoles b with
      | none => false
      | some c => s.getLsbD (8*c+i) := by
  unfold expandWide
  rw [getLsbD_bitVecOfFn _ _ _ (by omega), show (8*b+i)/8 = b by omega,
    show (8*b+i)%8 = i by omega]

attribute [local irreducible] compactWide expandWide

theorem compactWide_expandWide (s : CompactSig) : compactWide (expandWide s) = s := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  let b := k/8
  let i := k%8
  have hb : b < S_BYTES := by dsimp only [b]; omega
  have hi : i < 8 := Nat.mod_lt _ (by decide)
  have hb' : liftByte wideHoles b < WIDE_BYTES := lift_end ▸ lift_lt wideHoles hb
  rw [show k = 8*b+i from (Nat.div_add_mod k 8).symm, compact_bit _ hb hi,
    expand_bit _ hb' hi, lower_lift]

private def HolesZero (s : Sig) : Prop :=
  ∀ b ∈ wideHoles, ∀ i < 8, s.getLsbD (8*b+i) = false

private theorem expand_zero (s : CompactSig) : HolesZero (expandWide s) := by
  intro b hb i hi
  have hbound : ∀ j ∈ wideHoles, j < WIDE_BYTES := by decide
  rw [expand_bit _ (hbound b hb) hi, (lower_none holes_sorted b).mpr hb]

private theorem expand_compact_aligned {s : Sig} (hz : HolesZero s) : expandWide (compactWide s) = s := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  let b := k/8
  let i := k%8
  have hb : b < WIDE_BYTES := by dsimp only [b]; omega
  have hi : i < 8 := Nat.mod_lt _ (by decide)
  rw [show k = 8*b+i from (Nat.div_add_mod k 8).symm, expand_bit _ hb hi]
  cases he : lowerByte wideHoles b with
  | none => exact (hz b ((lower_none holes_sorted b).mp he) i hi).symm
  | some c =>
    have hc : c < S_BYTES := by
      by_cases hc : c < S_BYTES
      · exact hc
      · have hle := lift_mono wideHoles (Nat.le_of_not_lt hc)
        rw [lift_end, lift_lower he] at hle
        omega
    exact (compact_bit s hc hi).trans (congrArg (fun j => s.getLsbD (8*j+i)) (lift_lower he))

/-! ### Normalized and full openings -/

def clearLow8 (y : Node) : Node := y &&& ~~~(255#129)
def restoreLower (y0 x : Node) : Node := y0 ||| (x &&& 255#129)

private theorem lowMask_bit (k : Nat) : (255#129).getLsbD k = decide (k < 8) := by
  rw [← BitVec.testBit_toNat]
  change ((2:Nat)^8-1).testBit k = _
  exact Nat.testBit_two_pow_sub_one 8 k

private theorem clearLow8_bit (y : Node) {i : Nat} (hi : i < 129) :
    (clearLow8 y).getLsbD i = (y.getLsbD i && !decide (i < 8)) := by
  simp only [clearLow8, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and, lowMask_bit]

private theorem low_zero_iff (v : Nat) :
    v % 256 = 0 ↔ ∀ i < 8, v.testBit i = false := by
  change v % 2^8 = 0 ↔ _
  constructor
  · intro h i hi
    have he := congrArg (fun n : Nat => n.testBit i) h
    simpa only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and, Nat.zero_testBit] using he
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hi : i < 8 <;> simp [hi, h]

private theorem clearLow8_low (y : Node) : (clearLow8 y).toNat % 256 = 0 := by
  apply (low_zero_iff _).mpr
  intro i hi
  rw [BitVec.testBit_toNat, clearLow8_bit _ (by omega)]
  simp [hi]

private theorem clearLow8_self {y : Node} (hy : y.toNat % 256 = 0) : clearLow8 y = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [clearLow8_bit _ hi]
  by_cases h : i < 8
  · have hb := (low_zero_iff _).mp hy i h
    rw [BitVec.testBit_toNat] at hb
    simp [h, hb]
  · simp [h]

theorem restoreLower_clear {x y : Node} (ha : x.toNat % 256 = y.toNat % 256) :
    restoreLower (clearLow8 y) x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [restoreLower, BitVec.getLsbD_or, BitVec.getLsbD_and, lowMask_bit, clearLow8_bit _ hi]
  by_cases h : i < 8
  · have hb := congrArg (fun n : Nat => n.testBit i) ha
    change (x.toNat % 2^8).testBit i = (y.toNat % 2^8).testBit i at hb
    simpa only [h, decide_true, Bool.not_true, Bool.and_false, Bool.false_or, Bool.and_true,
      Nat.testBit_mod_two_pow, Bool.true_and, BitVec.testBit_toNat] using hb
  · simp [h]

theorem clearLow8_restoreLower (y0 x : Node) : clearLow8 (restoreLower y0 x) = clearLow8 y0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [clearLow8_bit _ hi, restoreLower, BitVec.getLsbD_or, BitVec.getLsbD_and, lowMask_bit]
  by_cases h : i < 8 <;> simp [h]

/-- Only Merkle slots whose first Wide byte was deleted. -/
def shortMerkle (j : Fin N_MERKLE_UNCARRY) : Prop := 15 * (N_CHAIN_LIKE + j.val) ∈ wideHoles
instance instDecidableShortMerkle (j : Fin N_MERKLE_UNCARRY) : Decidable (shortMerkle j) :=
  inferInstanceAs (Decidable (_ ∈ wideHoles))

def stageNormalized (p : ParsedSig) : ParsedSig := {p with authTopRem := 256 * p.authTopRem}
def wideForPack (p : ParsedSig) : ParsedSig := {p with authTopRem := 256 * (p.authTopRem / 161)}

private def clearSlots (p : ParsedSig) : ParsedSig :=
  {p with merkle := fun j => if shortMerkle j then clearLow8 (p.merkle j) else p.merkle j}

def normalizeOpening (p : ParsedSig) : ParsedSig :=
  {p with authTopRem := p.authTopRem / 161
          merkle := fun j => if shortMerkle j then clearLow8 (p.merkle j) else p.merkle j}

def NormalizedEncodable (p : ParsedSig) : Prop :=
  Encodable (stageNormalized p) ∧ ∀ j, shortMerkle j → (p.merkle j).toNat % 256 = 0

def encodeNormalized (p : ParsedSig) : CompactSig := compactWide (encodeSig (stageNormalized p))

/-- Stage the full opening directly, retaining original lower labels until their bytes are deleted. -/
def encodeCompactSig (p : ParsedSig) : CompactSig := compactWide (encodeSig (wideForPack p))

def unstageWide (p : ParsedSig) : ParsedSig := {p with authTopRem := p.authTopRem / 256}
def decodeCompactSig (s : CompactSig) : Option ParsedSig := (decodeSig (expandWide s)).map unstageWide

private theorem unstage_stage (p : ParsedSig) : unstageWide (stageNormalized p) = p := by
  simp only [unstageWide, stageNormalized, Nat.mul_div_cancel_left _ (by decide : 0 < 256)]

private theorem stage_unstage (p : ParsedSig) (h : p.authTopRem % 256 = 0) :
    stageNormalized (unstageWide p) = p := by
  have hd := Nat.div_add_mod p.authTopRem 256
  rw [h, Nat.add_zero] at hd
  simp only [stageNormalized, unstageWide, hd]

private theorem normalized_full {p : ParsedSig} (hp : Encodable (wideForPack p)) :
    NormalizedEncodable (normalizeOpening p) := by
  obtain ⟨a,b,c,d,e,f⟩ := hp
  refine ⟨⟨a,b,c,d,e,?_⟩, ?_⟩
  · intro j
    change InMerkle (if shortMerkle j then clearLow8 (p.merkle j) else p.merkle j)
    split
    · exact Nat.lt_of_le_of_lt Nat.and_le_left (f j)
    · exact f j
  · intro j hj
    simp only [normalizeOpening, if_pos hj, clearLow8_low]

theorem normalized_top_lt {p : ParsedSig} (hp : NormalizedEncodable p) :
    p.authTopRem < AUTH_TOP_HI_RADIX * 2^96 := by
  have h : 256 * p.authTopRem < AUTH_TOP_HI_RADIX * 2^104 := hp.1.2.1
  omega

private theorem topHole_mem : REGION0_BYTES ∈ wideHoles := by decide

private theorem hole_kind {b : Nat} (hb : b ∈ wideHoles) :
    b = REGION0_BYTES ∨ ∃ j : Fin N_MERKLE_UNCARRY, b = 15*(N_CHAIN_LIKE+j.val) := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hb
  by_cases h : l = 3
  · exact Or.inl (by simp [wideHoleFor, h, REGION0_BYTES])
  · have hsmall : l < 2 := by
      simp [searchedLayers] at hl
      omega
    exact Or.inr ⟨⟨12+9*l, by change 12+9*l < 37; omega⟩, if_neg h⟩

private theorem encode_top_bit (p : ParsedSig) (i : Nat) (hi : i < 8) :
    (encodeSig p).getLsbD (8*REGION0_BYTES+i) = p.authTopRem.testBit i := by
  have h0 : ¬BIT_OFF_R1 + i < BIT_OFF_R1 := by omega
  have h1 : BIT_OFF_R1 + i < BIT_OFF_R2 := by change 20520+i < 21040; omega
  change (encodeSig p).getLsbD (BIT_OFF_R1+i) = _
  unfold encodeSig
  rw [getLsbD_bitVecOfFn _ _ _ (by change 20520+i < 22600; omega)]
  simp only [h0, h1, ↓reduceDIte, Nat.add_sub_cancel_left, Nat.div_eq_of_lt (by omega : i < 104),
    Nat.mod_eq_of_lt (by omega : i < 104), ParsedSig.carryRem, ↓reduceDIte]

private theorem encode_merkle_bit (p : ParsedSig) (j : Fin N_MERKLE_UNCARRY) (i : Nat) (hi : i < 8) :
    (encodeSig p).getLsbD (8*(15*(N_CHAIN_LIKE+j.val))+i) = (p.merkle j).getLsbD i := by
  let k := 8*(15*(N_CHAIN_LIKE+j.val))+i
  have hj : j.val < 37 := j.isLt
  have h0 : k < BIT_OFF_R1 := by change 8*(15*(134+j.val))+i < 20520; omega
  have hd : k / 120 = N_CHAIN_LIKE+j.val := by dsimp only [k]; omega
  have hm : k % 120 = i := by dsimp only [k]; omega
  change (encodeSig p).getLsbD k = _
  unfold encodeSig
  rw [getLsbD_bitVecOfFn _ _ _ (by change k < 22600; change k < 20520 at h0; omega)]
  simp only [h0, ↓reduceDIte, hd, hm, Nat.add_sub_cancel_left,
    show ¬ N_CHAIN_LIKE+j.val < N_CHAIN_LIKE by omega]

private theorem clearLow8_high (y : Node) (i : Nat) (hi : 8 ≤ i) :
    (clearLow8 y).getLsbD i = y.getLsbD i := by
  by_cases h : i < 129
  · rw [clearLow8_bit _ h]
    simp [Nat.not_lt.mpr hi]
  · rw [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h), BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h)]

private theorem clearLow8_digit (y : Node) : (clearLow8 y).toNat / 2^120 = y.toNat / 2^120 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, BitVec.testBit_toNat, BitVec.testBit_toNat]
  exact clearLow8_high _ _ (by omega)

private theorem clearSlots_keptBit (p : ParsedSig) (j : Fin N_MERKLE_UNCARRY) (bit : Nat)
    (hs : shortMerkle j → 8 ≤ bit) :
    (p.merkle j).getLsbD bit = ((clearSlots p).merkle j).getLsbD bit := by
  by_cases h : shortMerkle j
  · simpa only [clearSlots, if_pos h] using (clearLow8_high (p.merkle j) bit (hs h)).symm
  · simp only [clearSlots, if_neg h]

private theorem smallDigitsOf_clearSlots (p : ParsedSig) : smallDigitsOf (clearSlots p) = smallDigitsOf p := by
  have hd : ∀ j, ((clearSlots p).merkle j).toNat / 2^120 = (p.merkle j).toNat / 2^120 := by
    intro j
    change (if shortMerkle j then clearLow8 (p.merkle j) else p.merkle j).toNat / 2^120 = _
    split
    · exact clearLow8_digit _
    · rfl
  simp only [smallDigitsOf, hd] <;> rfl

attribute [local irreducible] smallDigitsOf FracCodec.encode

/-- Clearing lower slots before or after writing Wide has identical surviving
    bits. In particular the Merkle high digits in SMALL are exactly the same. -/
private theorem encode_clear_kept (p : ParsedSig) (b i : Nat)
    (hb : b < WIDE_BYTES) (keep : b ∉ wideHoles) (hi : i < 8) :
    (encodeSig p).getLsbD (8*b+i) = (encodeSig (clearSlots p)).getLsbD (8*b+i) := by
  let k := 8*b+i
  have hk : k < 8*WIDE_BYTES := by dsimp only [k]; omega
  change (encodeSig p).getLsbD k = (encodeSig (clearSlots p)).getLsbD k
  unfold encodeSig
  rw [getLsbD_bitVecOfFn _ _ _ hk, getLsbD_bitVecOfFn _ _ _ hk]
  by_cases h0 : k < BIT_OFF_R1
  · simp only [dif_pos h0]
    by_cases hs : k/120 < N_CHAIN_LIKE
    · simp only [dif_pos hs]; rfl
    · simp only [dif_neg hs]
      let j : Fin N_MERKLE_UNCARRY := ⟨k/120-N_CHAIN_LIKE, by
        change k < 20520 at h0; change k/120-134 < 37; omega⟩
      apply clearSlots_keptBit p j
      intro hj
      by_cases h : 8 ≤ k%120
      · exact h
      · exfalso
        have bj : b = 15*(N_CHAIN_LIKE+j.val) := by
          change b = 15*(134+(k/120-134))
          have hbase : 134 ≤ k/120 := Nat.le_of_not_lt hs
          dsimp only [k] at h hbase ⊢
          omega
        exact keep (bj.symm ▸ hj)
  · simp only [dif_neg h0, smallDigitsOf_clearSlots]
    rfl

private theorem compact_encode_clear (p : ParsedSig) :
    compactWide (encodeSig p) = compactWide (encodeSig (clearSlots p)) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  let b := k/8
  let i := k%8
  have hb : b < S_BYTES := by dsimp only [b]; omega
  have hi : i < 8 := Nat.mod_lt _ (by decide)
  have bound : liftByte wideHoles b < WIDE_BYTES := lift_end ▸ lift_lt wideHoles hb
  have keep : liftByte wideHoles b ∉ wideHoles := by
    intro hm
    have miss := (lower_none holes_sorted _).mpr hm
    rw [lower_lift] at miss
    cases miss
  rw [show k = 8*b+i from (Nat.div_add_mod k 8).symm, compact_bit _ hb hi, compact_bit _ hb hi]
  exact encode_clear_kept p _ _ bound keep hi

theorem encodeCompactSig_eq_normalized (p : ParsedSig) :
    encodeCompactSig p = encodeNormalized (normalizeOpening p) :=
  compact_encode_clear (wideForPack p)

attribute [local irreducible] encodeSig decodeSig

private theorem encoded_normal_zero (p : ParsedSig)
    (h : ∀ j, shortMerkle j → (p.merkle j).toNat % 256 = 0) :
    HolesZero (encodeSig (stageNormalized p)) := by
  intro b hb i hi
  rcases hole_kind hb with rfl | ⟨j, rfl⟩
  · rw [encode_top_bit _ _ hi]
    exact (low_zero_iff _).mp (by change (256*p.authTopRem)%256 = 0; omega) i hi
  · rw [encode_merkle_bit _ _ _ hi]
    exact (BitVec.testBit_toNat _).symm.trans ((low_zero_iff _).mp (h j hb) i hi)

private theorem decoded_wide_zero {s : CompactSig} {w : ParsedSig}
    (hw : decodeSig (expandWide s) = some w) :
    w.authTopRem % 256 = 0 ∧ ∀ j, shortMerkle j → (w.merkle j).toNat % 256 = 0 := by
  have hz := expand_zero s
  have he := encodeSig_decodeSig hw
  constructor
  · apply (low_zero_iff _).mpr
    intro i hi
    rw [← encode_top_bit _ _ hi, he]
    exact hz _ topHole_mem i hi
  · intro j hj
    apply (low_zero_iff _).mpr
    intro i hi
    rw [BitVec.testBit_toNat, ← encode_merkle_bit _ _ _ hi, he]
    exact hz _ hj i hi

theorem decodeCompactSig_encodeNormalized (p : ParsedSig) (hp : NormalizedEncodable p) :
    decodeCompactSig (encodeNormalized p) = some p := by
  unfold decodeCompactSig encodeNormalized
  rw [expand_compact_aligned (encoded_normal_zero p hp.2), decodeSig_encodeSig hp.1,
    Option.map_some, unstage_stage]

theorem decodeCompactSig_encodeCompactSig (p : ParsedSig) (hp : Encodable (wideForPack p)) :
    decodeCompactSig (encodeCompactSig p) = some (normalizeOpening p) := by
  rw [encodeCompactSig_eq_normalized, decodeCompactSig_encodeNormalized _ (normalized_full hp)]

theorem encodeNormalized_decodeCompactSig {s : CompactSig} {p : ParsedSig}
    (h : decodeCompactSig s = some p) : encodeNormalized p = s := by
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold encodeNormalized
  rw [stage_unstage w (decoded_wide_zero hw).1, encodeSig_decodeSig hw, compactWide_expandWide]

theorem decodeCompactSig_normalized {s : CompactSig} {p : ParsedSig}
    (h : decodeCompactSig s = some p) : NormalizedEncodable p := by
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨ht, hm⟩ := decoded_wide_zero hw
  refine ⟨?_, hm⟩
  rw [stage_unstage w ht]
  exact decodeSig_encodable hw

/-- Honest staging fits the last (possibly incomplete) top high bucket. -/
theorem authTopStrip_stage_lt {y : Node} (hy : InMerkle y) :
    256 * ((authTopStrip y).1 / 161) < AUTH_TOP_HI_RADIX * 2^104 := by
  change y.toNat < 136 * 2^120 at hy
  change 256 * (y.toNat / 128500 / 161) < 111 * 2^104
  omega

/-- The nonnegative difference is congruent to x-r, even when x%161 < r%161. -/
def topDigit (x r : Nat) : Nat := (22 * (x % 161 + 161 - r % 161)) % 161

def restoreTop (q' : Nat) (x : Node) (r : Nat) : Option Node :=
  authTopReconstruct (161*q' + topDigit x.toNat r) r

private theorem topDigit_strip (q r x : Nat) (h : x % 161 = (128500*q+r) % 161) :
    topDigit x r = q % 161 := by
  have hy := Nat.div_add_mod (128500*q+r) 161
  have hr := Nat.div_add_mod r 161
  have hr' := Nat.mod_lt r (by decide : 0 < 161)
  have eq : 22*(x%161+161-r%161) + 161*(22*((128500*q+r)/161)) =
      q + 161*(17559*q + 22*(1+r/161)) := by omega
  have hm := congrArg (fun n : Nat => n % 161) eq
  change (_ + 161*_) % 161 = (_ + 161*_) % 161 at hm
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at hm
  exact hm

theorem restoreTop_strip {x y : Node} (hy : InMerkle y) (ha : x.toNat % 161 = y.toNat % 161) :
    restoreTop (y.toNat / HMSG_T_MSG / 161) x (y.toNat % HMSG_T_MSG) = some y := by
  have hd : topDigit x.toNat (y.toNat % HMSG_T_MSG) = (y.toNat / HMSG_T_MSG) % 161 :=
    topDigit_strip _ _ _ (by rw [Nat.div_add_mod]; exact ha)
  unfold restoreTop
  rw [hd, Nat.div_add_mod]
  exact authTopReconstruct_strip hy

/-- Successful reconstruction determines both the wire quotient and the carry.
    In particular, two accepted restorations cannot strip to different q′. -/
theorem restoreTop_converse {q' r : Nat} {x y : Node} (hr : r < HMSG_T_MSG)
    (h : restoreTop q' x r = some y) :
    y.toNat / HMSG_T_MSG / 161 = q' ∧ y.toNat % HMSG_T_MSG = r := by
  let d := topDigit x.toNat r
  let v := (161*q'+d)*HMSG_T_MSG+r
  change (if v < MERKLE_RADIX then some (BitVec.ofNat 129 v) else none) = some y at h
  split at h
  · rename_i hv
    have hn : y.toNat = v := by
      rw [← Option.some.inj h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
        (Nat.lt_trans hv (Nat.lt_trans merkleRadix_lt (by decide)))]
    have hd : d < 161 := Nat.mod_lt _ (by decide)
    rw [hn]
    dsimp only [v, HMSG_T_MSG] at *
    constructor <;> omega
  · cases h

private theorem topCandidate_mod (q x r : Nat) :
    ((161*q + topDigit x r)*HMSG_T_MSG + r) % 161 = x % 161 := by
  let a := x%161 + 161 - r%161
  have ha : a + r%161 = x%161+161 := by
    have hr := Nat.mod_lt r (by decide : 0 < 161)
    dsimp only [a]; omega
  have hx := Nat.div_add_mod x 161
  have hr := Nat.div_add_mod r 161
  have hd := Nat.div_add_mod (22*a) 161
  have he : ((161*q + (22*a)%161)*128500+r) + 161*(128500*((22*a)/161)+x/161) =
      x + 161*(128500*q+17559*a+1+r/161) := by omega
  have hm := congrArg (fun n : Nat => n % 161) he
  change (_ + 161*_) % 161 = (_ + 161*_) % 161 at hm
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at hm
  exact hm

/-- Both orientations obey the same residue law. This characterizes the
    accepted natural-number candidate, including the incomplete last bucket. -/
theorem restoreTop_some_iff {q' r : Nat} {x y : Node} (hr : r < HMSG_T_MSG) :
    restoreTop q' x r = some y ↔ InMerkle y ∧ y.toNat / HMSG_T_MSG / 161 = q' ∧
      y.toNat % HMSG_T_MSG = r ∧ x.toNat % 161 = y.toNat % 161 := by
  constructor
  · intro h
    have parts := restoreTop_converse hr h
    have hy : InMerkle y := authTopReconstruct_inMerkle h
    refine ⟨hy, parts.1, parts.2, ?_⟩
    let v := (161*q' + topDigit x.toNat r)*HMSG_T_MSG+r
    change (if v < MERKLE_RADIX then some (BitVec.ofNat 129 v) else none) = some y at h
    split at h
    · rename_i hv
      rw [← Option.some.inj h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
        (Nat.lt_trans hv (Nat.lt_trans merkleRadix_lt (by decide)))]
      exact (topCandidate_mod q' x.toNat r).symm
    · cases h
  · rintro ⟨hy, hq, hrem, ha⟩
    rw [← hq, ← hrem]
    exact restoreTop_strip hy ha

/-- Reinsert the full top quotient and each restored opposite of this opening.
    Stripping that record recovers exactly the original accepted byte string. -/
theorem encodeCompactSig_restored {s : CompactSig} {p : ParsedSig}
    (hs : decodeCompactSig s = some p) (computed : Fin N_MERKLE_UNCARRY → Node)
    {x y : Node} {r : Nat} (hr : r < HMSG_T_MSG) (hy : restoreTop p.authTopRem x r = some y) :
    encodeCompactSig {p with authTopRem := y.toNat / HMSG_T_MSG
                             merkle := fun j => if shortMerkle j then restoreLower (p.merkle j) (computed j)
                                                else p.merkle j} = s := by
  have hq := (restoreTop_converse hr hy).1
  have lows := (decodeCompactSig_normalized hs).2
  rw [encodeCompactSig_eq_normalized]
  apply Eq.trans _ (encodeNormalized_decodeCompactSig hs)
  apply congrArg encodeNormalized
  unfold normalizeOpening
  simp only [hq]
  congr 1
  funext j
  by_cases hj : shortMerkle j
  · simp only [if_pos hj, clearLow8_restoreLower, clearLow8_self (lows j hj)]
  · simp only [if_neg hj]

end ShrincsGolfCandidate.M167_2832
