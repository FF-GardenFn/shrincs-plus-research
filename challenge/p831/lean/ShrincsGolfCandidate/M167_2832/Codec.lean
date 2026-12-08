-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.Params
import ShrincsGolfCandidate.M167_2832.FracCodec
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Wide (2,832 bytes) and pilot (2,831 bytes) signature codecs

Wide is a bit-exact match to `wave3_ref.c` lines 734–910 (`encode_sig` / `decode_sig`):
- **Region 0** (`0..2,565 B`, bits `0..20,520`):
  - `134` chain-like nodes (`5` step1 + `129` regular chains) × 15 B (`lo120`),
  - `37` uncarried Merkle nodes (`4` BGS top + `9+9+8+7` HT auth) × 15 B (`lo120`).
- **Region 1** (`2,565..2,630 B`, bits `20,520..21,040`):
  - `5` carried Merkle remainders (`auth_top_rem`, `auth0_rem[0..3]`) × 13 B (`lo104`).
- **Region 2** (`2,630..2,658 B`, bits `21,040..21,264`):
  - `r` low 96 bits (12 B) + `mid128` (16 B, bit 120 of `chainLike[0..127]`).
- **Region 3** (`2,658..2,832 B`, bits `21,264..22,656`):
  - `SMALL174` (174 B = 1,392 bits), mixed-radix encoding of `181` small digits (`smallRadList`).

The pilot removes byte 2565 from Wide. Its decoder inserts a zero there;
`ParsedSig.authTopRem` on compact decode is the quotient with its low byte cleared.
-/

namespace ShrincsGolfCandidate.M167_2832

open ShrincsGolf

/-- Accepted Wide type; its packing and machine-buffer lemmas keep their original names. -/
abbrev Sig := Bytes WIDE_BYTES

/-- External pilot signature (22,648 bits). -/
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
  · change nd.toNat / 52410 < 209 * 2 ^ 104; omega
  · change nd.toNat / 52410 < 209 * 2 ^ 104; omega
  · change nd.toNat / 39270 < 279 * 2 ^ 104; omega
  · change nd.toNat / 52410 < 209 * 2 ^ 104; omega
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

/-! ### `SMALL174` 181-Digit Mixed-Radix Table -/

def smallRadList : List Nat :=
  [htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3,
   AUTH_TOP_HI_RADIX,
   htAuth0HiRadix 0, htAuth0HiRadix 1, htAuth0HiRadix 2, htAuth0HiRadix 3,
   128]
  ++ (List.replicate N_STEP1 HI_1
  ++ (List.replicate N_CHAINS HI_A
  ++ List.replicate N_MERKLE_UNCARRY HI_A))

theorem smallRadList_length : smallRadList.length = SMALL_DIGITS := by
  unfold smallRadList
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
    N_STEP1, N_CHAINS, N_MERKLE_UNCARRY, SMALL_DIGITS]

theorem smallRadList_prod_eq :
    smallRadList.prod =
      835543 * 835543 * 816602 * 3342171 * 132 * 209 * 209 * 279 * 209 * 128 *
      241 ^ 5 * 167 ^ 166 := by
  unfold smallRadList
  rw [List.prod_append, List.prod_append, List.prod_append,
    List.prod_replicate, List.prod_replicate, List.prod_replicate]
  change (835543 * (835543 * (816602 * (3342171 * (132 * (209 * (209 * (279 * (209 * (128 * 1)))))))))) *
      (241 ^ 5 * (167 ^ 129 * 167 ^ 37)) = _
  ring

theorem smallRadList_prod_lt : smallRadList.prod < 2 ^ (8 * SMALL_BYTES) := by
  rw [smallRadList_prod_eq]
  unfold SMALL_BYTES
  -- 167^166 * 241^5 * head < 2^1392: fast exact check via `decide +kernel`
  decide +kernel

/-! ### Bit-Exact 4-Region Packing & Unpacking (`Sig = BitVec 22656`) -/

abbrev BIT_OFF_R1    : Nat := 8 * REGION0_BYTES                         -- 20520
abbrev BIT_OFF_R2    : Nat := 8 * (REGION0_BYTES + REGION1_BYTES)       -- 21040
abbrev BIT_OFF_MID   : Nat := BIT_OFF_R2 + 96                           -- 21136
abbrev BIT_OFF_SMALL : Nat := BIT_OFF_R2 + 8 * REGION2_BYTES            -- 21264
abbrev SMALL_BITS    : Nat := 8 * SMALL_BYTES                           -- 1392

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
  let mid7 : Nat :=
    (∑ k ∈ Finset.range 6,
      if hk : k < 6 then
        if (p.chains ⟨123 + k, by unfold N_CHAINS; omega⟩).getLsbD 120 then 2 ^ k else 0
      else 0) +
    (if p.r.getLsbD 96 then 64 else 0)
  let dHead : List Nat :=
    [p.rHt 0, p.rHt 1, p.rHt 2, p.rHt 3,
     p.authTopRem / 2 ^ 104,
     p.auth0Rem 0 / 2 ^ 104, p.auth0Rem 1 / 2 ^ 104, p.auth0Rem 2 / 2 ^ 104, p.auth0Rem 3 / 2 ^ 104,
     mid7]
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
        else 0) +
      (if p.r.getLsbD 96 then 64 else 0) < 128 := by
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
    split_ifs <;> omega
  have hHead : FracCodec.valid
      [htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3, AUTH_TOP_HI_RADIX,
       htAuth0HiRadix 0, htAuth0HiRadix 1, htAuth0HiRadix 2, htAuth0HiRadix 3, 128]
      [p.rHt 0, p.rHt 1, p.rHt 2, p.rHt 3, p.authTopRem / 2 ^ 104,
       p.auth0Rem 0 / 2 ^ 104, p.auth0Rem 1 / 2 ^ 104, p.auth0Rem 2 / 2 ^ 104, p.auth0Rem 3 / 2 ^ 104,
       (∑ k ∈ Finset.range 6,
         if hk : k < 6 then
           if (p.chains ⟨123 + k, by unfold N_CHAINS; omega⟩).getLsbD 120 then 2 ^ k else 0
         else 0) +
       (if p.r.getLsbD 96 then 64 else 0)] = true := by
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

/-- Pack a `ParsedSig` into the canonical 2,832-byte (`22,656`-bit) wire signature. -/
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

/-- Assemble a `ParsedSig` from raw bytes and decoded `SMALL174` digits. -/
def mkDecodedSig (raw : Sig) (digs : List Nat) : ParsedSig :=
  let d (k : Nat) : Nat := digs.getD k 0
  let mid7 := d 9
  let rLo96 := raw.extractLsb' BIT_OFF_R2 96
  let r : RVal := BitVec.ofNat R_BITS (rLo96.toNat + (if mid7.testBit 6 then 2 ^ 96 else 0))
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

/-- Unpack and canonically validate a 2,832-byte wire signature. -/
def decodeSig (raw : Sig) : Option ParsedSig :=
  let smallVal := (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat
  match FracCodec.decodeChecked smallRadList smallVal with
  | none => none
  | some digs => some (mkDecodedSig raw digs)

/-! ### Exact Invertibility Proofs (`decodeSig_encodeSig` and `encodeSig_decodeSig`) -/

private theorem testBit_mid7_sum (b : Fin 6 → Bool) (b6 : Bool) (k : Nat) (hk : k < 7) :
    ((∑ j ∈ Finset.range 6, if h : j < 6 then if b ⟨j, h⟩ then 2 ^ j else 0 else 0) +
      if b6 then 64 else 0).testBit k =
    if h : k < 6 then b ⟨k, h⟩ else b6 := by
  have hsum : (∑ j ∈ Finset.range 6, if h : j < 6 then if b ⟨j, h⟩ then 2 ^ j else 0 else 0) =
      (if b 0 then 1 else 0) + (if b 1 then 2 else 0) + (if b 2 then 4 else 0) +
      (if b 3 then 8 else 0) + (if b 4 then 16 else 0) + (if b 5 then 32 else 0) := by
    simp [Finset.sum_range_succ]
  rw [hsum]
  have hcases : ∀ (c0 c1 c2 c3 c4 c5 c6 : Bool) (k : Fin 7),
      (((if c0 then 1 else 0) + (if c1 then 2 else 0) + (if c2 then 4 else 0) +
        (if c3 then 8 else 0) + (if c4 then 16 else 0) + (if c5 then 32 else 0)) +
        if c6 then 64 else 0).testBit k.val =
      match k.val with
      | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | _ => c6 := by
    decide
  have hk' := hcases (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) b6 ⟨k, hk⟩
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
      (∑ k ∈ Finset.range 6,
        if hk : k < 6 then
          if (p.chains ⟨123 + k, by unfold N_CHAINS; omega⟩).getLsbD 120 then 2 ^ k else 0
        else 0) +
      (if p.r.getLsbD 96 then 64 else 0) := rfl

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
    (hrEq : BitVec.ofNat R_BITS ((raw.extractLsb' BIT_OFF_R2 96).toNat +
      if ((smallDigitsOf p).getD 9 0).testBit 6 then 2 ^ 96 else 0) = p.r)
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
  have hmid7Bit : ∀ k < 7,
      ((smallDigitsOf p).getD 9 0).testBit k =
      if h : k < 6 then (p.chains ⟨123 + k, by unfold N_CHAINS; omega⟩).getLsbD 120 else p.r.getLsbD 96 := by
    intro k hk
    have hget9 : (smallDigitsOf p).getD 9 0 =
        (∑ j ∈ Finset.range 6, if h : j < 6 then if (p.chains ⟨123 + j, by unfold N_CHAINS; omega⟩).getLsbD 120 then 2 ^ j else 0 else 0) +
        (if p.r.getLsbD 96 then 64 else 0) := rfl
    rw [hget9]
    exact testBit_mid7_sum (fun j => (p.chains ⟨123 + j.val, by have := j.isLt; unfold N_CHAINS; omega⟩).getLsbD 120) (p.r.getLsbD 96) k hk
  have hrLoExt : (encodeSig p).extractLsb' BIT_OFF_R2 96 = p.r.extractLsb' 0 96 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, Nat.zero_add, encodeSig]
    rw [getLsbD_bitVecOfFn _ _ _ (by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES WIDE_BYTES; omega)]
    have h0 : ¬ (BIT_OFF_R2 + k < BIT_OFF_R1) := by unfold BIT_OFF_R2 BIT_OFF_R1 REGION0_BYTES REGION1_BYTES; omega
    have h1 : ¬ (BIT_OFF_R2 + k < BIT_OFF_R2) := by omega
    have h2 : BIT_OFF_R2 + k < BIT_OFF_MID := by unfold BIT_OFF_MID; omega
    simp [h0, h1, h2]
  have hrEq : BitVec.ofNat R_BITS (((encodeSig p).extractLsb' BIT_OFF_R2 96).toNat +
      if ((smallDigitsOf p).getD 9 0).testBit 6 then 2 ^ 96 else 0) = p.r := by
    rw [hrLoExt, hmid7Bit 6 (by decide), dif_neg (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    have hlo : (p.r.extractLsb' 0 96).toNat = p.r.toNat % 2 ^ 96 :=
      toNat_extractLsb'_zero p.r (by decide)
    have hb96 : (if p.r.getLsbD 96 then 2 ^ 96 else 0) = (p.r.toNat / 2 ^ 96) * 2 ^ 96 := by
      rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
      have hrLt : p.r.toNat < 2 ^ 97 := p.r.isLt
      have hq : p.r.toNat / 2 ^ 96 < 2 := by omega
      rw [Nat.mod_eq_of_lt hq]
      by_cases h1 : p.r.toNat / 2 ^ 96 = 1
      · rw [h1]; simp
      · have h0 : p.r.toNat / 2 ^ 96 = 0 := by omega
        rw [h0]; simp
    have hrec : p.r.toNat % 2 ^ 96 + p.r.toNat / 2 ^ 96 * 2 ^ 96 = p.r.toNat := by
      rw [Nat.mul_comm, Nat.add_comm]; exact Nat.div_add_mod _ _
    rw [hlo, hb96, hrec, Nat.mod_eq_of_lt p.r.isLt]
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
      rw [hmid7Bit (i.val - 128) (by omega), dif_pos hlt6]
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
    (hmid7Lt : digs.getD 9 0 < 128)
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
          (∑ j ∈ Finset.range 6, if h : j < 6 then if (digs.getD 9 0).testBit j then 2 ^ j else 0 else 0) +
          (if (digs.getD 9 0).testBit 6 then 64 else 0) := by
        rw [smallDigitsOf_getD_9]
        refine congrArg₂ (· + ·) ?_ ?_
        · apply Finset.sum_congr rfl; intro j hj
          have hj6 : j < 6 := Finset.mem_range.mp hj
          rw [dif_pos hj6, dif_pos hj6]
          have hge : ¬ (N_STEP1 + (123 + j) < 128) := by unfold N_STEP1; omega
          have hb : ((mkDecodedSig raw digs).chains ⟨123 + j, by unfold N_CHAINS; omega⟩).getLsbD 120 =
              (digs.getD 9 0).testBit j := by
            unfold mkDecodedSig; dsimp only
            rw [mkChainNode_getLsbD_120, if_neg hge, show N_STEP1 + (123 + j) - 128 = j by unfold N_STEP1; omega]
          rw [hb]
        · have hb96 : (mkDecodedSig raw digs).r.getLsbD 96 = (digs.getD 9 0).testBit 6 := by
            unfold mkDecodedSig; dsimp only
            rw [BitVec.getLsbD_ofNat]
            simp only [show (96 : Nat) < R_BITS by decide, decide_true, Bool.true_and]
            have hlo : (raw.extractLsb' BIT_OFF_R2 96).toNat < 2 ^ 96 := (raw.extractLsb' BIT_OFF_R2 96).isLt
            cases (digs.getD 9 0).testBit 6
            · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              exact Nat.testBit_lt_two_pow hlo
            · simp only [↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
              have hdiv : ((raw.extractLsb' BIT_OFF_R2 96).toNat + 2 ^ 96) / 2 ^ 96 = 1 := by
                rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hlo]
              simp only [hdiv]; rfl
          rw [hb96]
      rw [hget9]
      apply nat_eq_of_testBit_lt (n := 7) _ hmid7Lt
      · intro b hb
        rw [testBit_mid7_sum (fun j => (digs.getD 9 0).testBit j.val) ((digs.getD 9 0).testBit 6) b hb]
        split_ifs with h6
        · rfl
        · have : b = 6 := by omega
          subst this; rfl
      · have hsum : (∑ j ∈ Finset.range 6, if h : j < 6 then if (digs.getD 9 0).testBit j then 2 ^ j else 0 else 0) ≤
            ∑ j ∈ Finset.range 6, 2 ^ j := by
          apply Finset.sum_le_sum; intro j _; split_ifs
          · exact le_rfl
          · exact Nat.zero_le _
          · exact Nat.zero_le _
        have h63 : ∑ j ∈ Finset.range 6, 2 ^ j = 63 := by decide
        have hle63 : (∑ j ∈ Finset.range 6, if h : j < 6 then if (digs.getD 9 0).testBit j then 2 ^ j else 0 else 0) ≤ 63 :=
          hsum.trans_eq h63
        have hb6 : (if (digs.getD 9 0).testBit 6 then 64 else 0) ≤ 64 := by split_ifs <;> decide
        exact Nat.lt_of_le_of_lt (Nat.add_le_add hle63 hb6) (by decide)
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
        rw [BitVec.getLsbD_ofNat]
        simp only [show k - BIT_OFF_R2 < R_BITS by unfold R_BITS; omega, decide_true, Bool.true_and]
        have hrew : (raw.extractLsb' BIT_OFF_R2 96).toNat + (if (digs.getD 9 0).testBit 6 then 2 ^ 96 else 0) =
            (raw.extractLsb' BIT_OFF_R2 96).toNat + (if (digs.getD 9 0).testBit 6 then 1 else 0) * 2 ^ 96 := by
          split_ifs <;> simp
        rw [hrew, testBit_add_mul_two_pow _ _ 96 (k - BIT_OFF_R2) hbit, BitVec.testBit_toNat,
          BitVec.getLsbD_extractLsb']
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
            have hk' : k < 22656 := hk; have h3' : ¬ (k < 21264) := h3; change k - 21264 < 1392; omega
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
    have hmid7Lt : digs.getD 9 0 < 128 := hltAt 9 (by decide)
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

/-! ### Pilot wire: delete bits [20520,20528) of Wide -/

/-- Delete Wide byte 2565. All positions are counted from the least significant end. -/
def compactWide (raw : Sig) : CompactSig :=
  bitVecOfFn (8 * S_BYTES) fun k => raw.getLsbD (if k < BIT_OFF_R1 then k else k + 8)

/-- Insert a zero byte at the same position before invoking the Wide decoder. -/
def expandCompact (raw : CompactSig) : Sig :=
  bitVecOfFn (8 * WIDE_BYTES) fun k =>
    if k < BIT_OFF_R1 then raw.getLsbD k
    else if k < BIT_OFF_R1 + 8 then false else raw.getLsbD (k - 8)

theorem compactWide_getLsbD (raw : Sig) (k : Nat) (hk : k < 8 * S_BYTES) :
    (compactWide raw).getLsbD k = raw.getLsbD (if k < BIT_OFF_R1 then k else k + 8) := by
  unfold compactWide
  exact getLsbD_bitVecOfFn _ _ _ hk

theorem expandCompact_getLsbD (raw : CompactSig) (k : Nat) (hk : k < 8 * WIDE_BYTES) :
    (expandCompact raw).getLsbD k =
      if k < BIT_OFF_R1 then raw.getLsbD k
      else if k < BIT_OFF_R1 + 8 then false else raw.getLsbD (k - 8) := by
  unfold expandCompact
  exact getLsbD_bitVecOfFn _ _ _ hk

theorem compactWide_expandCompact (raw : CompactSig) : compactWide (expandCompact raw) = raw := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [compactWide_getLsbD _ _ hk]
  change k < 22648 at hk
  by_cases h : k < BIT_OFF_R1
  · rw [if_pos h, expandCompact_getLsbD _ _ (by change k < 22656; omega), if_pos h]
  · rw [if_neg h, expandCompact_getLsbD _ _ (by change k + 8 < 22656; omega),
      if_neg (by omega : ¬ k + 8 < BIT_OFF_R1), if_neg (by omega : ¬ k + 8 < BIT_OFF_R1 + 8),
      Nat.add_sub_cancel]

theorem expandCompact_compactWide_getLsbD (raw : Sig) (k : Nat) (hk : k < 8 * WIDE_BYTES) :
    (expandCompact (compactWide raw)).getLsbD k =
      if k < BIT_OFF_R1 then raw.getLsbD k
      else if k < BIT_OFF_R1 + 8 then false else raw.getLsbD k := by
  rw [expandCompact_getLsbD _ _ hk]
  by_cases h : k < BIT_OFF_R1
  · have hcompact : k < 8 * S_BYTES := by change k < 20520 at h; change k < 22648; omega
    simp only [if_pos h, compactWide_getLsbD raw k hcompact]
  · by_cases hh : k < BIT_OFF_R1 + 8
    · simp only [if_neg h, if_pos hh]
    · have hcompact : k - 8 < 8 * S_BYTES := by change k < 22656 at hk; change k - 8 < 22648; omega
      simp only [if_neg h, if_neg hh, compactWide_getLsbD raw (k - 8) hcompact,
        if_neg (by omega : ¬ k - 8 < BIT_OFF_R1), show k - 8 + 8 = k by omega]

def encodeCompactSig (p : ParsedSig) : CompactSig := compactWide (encodeSig p)
def decodeCompactSig (raw : CompactSig) : Option ParsedSig := decodeSig (expandCompact raw)

/-- Length-checked interface for inputs whose byte count is not statically known. -/
def decodeCompactBytes {n : Nat} (raw : Bytes n) : Option ParsedSig :=
  if h : n = S_BYTES then decodeCompactSig (cast (congrArg Bytes h) raw) else none

theorem encodeCompactSig_length (p : ParsedSig) :
    (bytes (n := S_BYTES) (encodeCompactSig p)).length = 2831 := by simp [bytes, S_BYTES]

theorem decodeCompactBytes_exact_length (raw : CompactSig) :
    decodeCompactBytes (n := S_BYTES) raw = decodeCompactSig raw := by simp [decodeCompactBytes]

theorem decodeCompactBytes_wrong_length {n : Nat} (raw : Bytes n) (h : n ≠ S_BYTES) :
    decodeCompactBytes raw = none := by simp [decodeCompactBytes, h]

/-- The value read for the Wide quotient after zero insertion. -/
def clearTopQuotient (q : Nat) : Nat := q / 256 * 256

def ParsedSig.clearTopByte (p : ParsedSig) : ParsedSig :=
  { p with authTopRem := clearTopQuotient p.authTopRem }

/-- Exact range of the compact decoder, as a predicate on Wide records. -/
def CompactEncodable (p : ParsedSig) : Prop := Encodable p ∧ p.authTopRem % 256 = 0

private theorem clearTopQuotient_div104 (q : Nat) : clearTopQuotient q / 2 ^ 104 = q / 2 ^ 104 := by
  change (q / 256 * 256) / (256 * 2 ^ 96) = q / (256 * 2 ^ 96)
  simp only [← Nat.div_div_eq_div_mul, Nat.mul_div_cancel (q / 256) (by decide : 0 < 256)]

private theorem clearTopQuotient_testBit (q k : Nat) :
    (clearTopQuotient q).testBit k = if k < 8 then false else q.testBit k := by
  by_cases hk : k < 8
  · rw [if_pos hk]
    have hm : clearTopQuotient q % 2 ^ 8 = 0 := by
      change q / 256 * 256 % 256 = 0
      rw [Nat.mul_mod_left]
    have hbit : (clearTopQuotient q % 2 ^ 8).testBit k = (0 : Nat).testBit k :=
      congrArg (fun n : Nat => n.testBit k) hm
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit] at hbit
    simpa only [hk, decide_true, Bool.true_and] using hbit
  · rw [if_neg hk]
    have hd : clearTopQuotient q / 2 ^ 8 = q / 2 ^ 8 := Nat.mul_div_cancel _ (by decide : 0 < 256)
    simpa only [Nat.testBit_div_two_pow, show 8 + (k - 8) = k by omega,
      show k - 8 + 8 = k by omega] using congrArg (fun n : Nat => n.testBit (k - 8)) hd

private theorem smallDigitsOf_clearTopByte (p : ParsedSig) : smallDigitsOf p.clearTopByte = smallDigitsOf p := by
  -- As in smallDigitsOf_getD_4 (line 450), only the five-cell prefix is needed.
  let withDigit (d : Nat) := (smallDigitsOf p).set 4 d
  change withDigit (clearTopQuotient p.authTopRem / 2 ^ 104) = withDigit (p.authTopRem / 2 ^ 104)
  exact congrArg withDigit (clearTopQuotient_div104 p.authTopRem)

theorem encodable_clearTopByte {p : ParsedSig} (hp : Encodable p) : Encodable p.clearTopByte :=
  ⟨hp.1, lt_of_le_of_lt (Nat.div_mul_le_self p.authTopRem 256) hp.2.1, hp.2.2⟩

/-- Commuting square: expanding the compact encoding clears exactly one field byte in Wide. -/
theorem expandCompact_encodeCompactSig (p : ParsedSig) :
    expandCompact (encodeCompactSig p) = encodeSig p.clearTopByte := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [encodeCompactSig, expandCompact_compactWide_getLsbD _ _ hk]
  have bit (f : Nat → Bool) : (bitVecOfFn (8 * WIDE_BYTES) f).getLsbD k = f k :=
    getLsbD_bitVecOfFn _ f k hk
  simp only [encodeSig, bit, smallDigitsOf_clearTopByte]
  by_cases h0 : k < BIT_OFF_R1
  · simp only [h0, ↓reduceIte, ↓reduceDIte]
    rfl
  · by_cases h1 : k < BIT_OFF_R2
    · simp only [h0, h1, ↓reduceIte, ↓reduceDIte, ParsedSig.carryRem]
      by_cases hc : (k - BIT_OFF_R1) / 104 = 0
      · have hbit : (k - BIT_OFF_R1) % 104 = k - BIT_OFF_R1 := Nat.mod_eq_of_lt (by omega)
        simp only [hc, ↓reduceDIte, ParsedSig.clearTopByte, clearTopQuotient_testBit, hbit]
        by_cases hh : k < BIT_OFF_R1 + 8
        · simp only [if_pos hh, if_pos (by omega : k - BIT_OFF_R1 < 8)]
        · simp only [if_neg hh, if_neg (by omega : ¬ k - BIT_OFF_R1 < 8)]
      · have hh : ¬ k < BIT_OFF_R1 + 8 := by omega
        simp only [hc, hh, ↓reduceIte, ↓reduceDIte, ParsedSig.clearTopByte]
    · have hh : ¬ k < BIT_OFF_R1 + 8 := by change ¬ k < 21040 at h1; change ¬ k < 20528; omega
      simp only [h0, h1, hh, ↓reduceIte, ↓reduceDIte]
      rfl

/-- Every encodable Wide record round-trips up to precisely the missing quotient byte. -/
theorem decodeCompactSig_encodeCompactSig {p : ParsedSig} (hp : Encodable p) :
    decodeCompactSig (encodeCompactSig p) = some p.clearTopByte := by
  unfold decodeCompactSig
  rw [expandCompact_encodeCompactSig]
  exact decodeSig_encodeSig (encodable_clearTopByte hp)

theorem decodeCompactSig_encodeCompactSig_of_compactEncodable {p : ParsedSig} (hp : CompactEncodable p) :
    decodeCompactSig (encodeCompactSig p) = some p := by
  rw [decodeCompactSig_encodeCompactSig hp.1]
  have hq : clearTopQuotient p.authTopRem = p.authTopRem := by
    have hm := hp.2
    unfold clearTopQuotient
    omega
  simp only [ParsedSig.clearTopByte, hq]

theorem encodeCompactSig_decodeCompactSig {raw : CompactSig} {p : ParsedSig}
    (h : decodeCompactSig raw = some p) : encodeCompactSig p = raw := by
  unfold encodeCompactSig
  rw [encodeSig_decodeSig (raw := expandCompact raw) h, compactWide_expandCompact]

theorem decodeCompactSig_encodable {raw : CompactSig} {p : ParsedSig}
    (h : decodeCompactSig raw = some p) : CompactEncodable p := by
  have hp := decodeSig_encodable (raw := expandCompact raw) h
  have hround := decodeCompactSig_encodeCompactSig hp
  rw [encodeCompactSig_decodeCompactSig h, h] at hround
  have hq := congrArg ParsedSig.authTopRem (Option.some.inj hround)
  change p.authTopRem = clearTopQuotient p.authTopRem at hq
  refine ⟨hp, ?_⟩
  calc p.authTopRem % 256 = clearTopQuotient p.authTopRem % 256 := congrArg (· % 256) hq
    _ = 0 := by simp [clearTopQuotient]

theorem decodeCompactSig_eq_some_iff (raw : CompactSig) (p : ParsedSig) :
    decodeCompactSig raw = some p ↔ CompactEncodable p ∧ encodeCompactSig p = raw := by
  constructor
  · intro h; exact ⟨decodeCompactSig_encodable h, encodeCompactSig_decodeCompactSig h⟩
  · rintro ⟨hp, rfl⟩; exact decodeCompactSig_encodeCompactSig_of_compactEncodable hp

private theorem expandCompact_small (raw : CompactSig) :
    (expandCompact raw).extractLsb' BIT_OFF_SMALL SMALL_BITS =
      raw.extractLsb' (BIT_OFF_SMALL - 8) SMALL_BITS := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
  rw [expandCompact_getLsbD _ _ (by change k < 1392 at hk; change 21264 + k < 22656; omega),
    if_neg (by change ¬ 21264 + k < 20520; omega : ¬ BIT_OFF_SMALL + k < BIT_OFF_R1),
    if_neg (by change ¬ 21264 + k < 20528; omega : ¬ BIT_OFF_SMALL + k < BIT_OFF_R1 + 8)]
  exact congrArg raw.getLsbD (by change 21264 + k - 8 = 21256 + k; omega)

-- Split on the checked digits of an arbitrary Wide input, as in the accepted
-- encodeSig_decodeSig (Codec.lean:1010–1014). No branch inspects the digit list.
private theorem decodeSig_eq_none_iff (raw : Sig) :
    decodeSig raw = none ↔ smallRadList.prod ≤ (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat := by
  have h : decodeSig raw = none ↔
      FracCodec.decodeChecked smallRadList (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat = none := by
    unfold decodeSig
    dsimp only
    cases FracCodec.decodeChecked smallRadList (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat with
    | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | some digs =>
      change some (mkDecodedSig raw digs) = none ↔ some digs = none
      constructor
      · intro hsig
        cases hsig
      · intro hdigs
        cases hdigs
  exact h.trans FracCodec.decodeChecked_eq_none

/-- At the exact wire length the only malformed bit strings are SMALL174 integers ≥ P. -/
theorem decodeCompactSig_eq_none_iff (raw : CompactSig) :
    decodeCompactSig raw = none ↔ smallRadList.prod ≤ (raw.extractLsb' (BIT_OFF_SMALL - 8) SMALL_BITS).toNat := by
  unfold decodeCompactSig
  have hwide := decodeSig_eq_none_iff (expandCompact raw)
  have hbound := congrArg (fun s : BitVec SMALL_BITS => smallRadList.prod ≤ s.toNat)
    (expandCompact_small raw)
  exact hwide.trans ⟨hbound.mp, hbound.mpr⟩

/-! ### Late reconstruction of the opposite top half -/

/-- 99 inverts 83,531 modulo 256; +255·carry represents subtraction even when x < carry.
    All arithmetic, including the radix check in `authTopReconstruct`, is in Nat. -/
def authTopRestore (q0 carry : Nat) (x : Node) : Option Node :=
  authTopReconstruct (q0 + (99 * (x.toNat + 255 * carry)) % 256) carry

private theorem topLowByte_strip (x y : Nat) (h : x % 256 = y % 256) :
    (99 * (x + 255 * (y % HMSG_T_MSG))) % 256 = (y / HMSG_T_MSG) % 256 := by
  let q := y / HMSG_T_MSG
  let r := y % HMSG_T_MSG
  have hy : 83531 * q + r = y := Nat.div_add_mod y HMSG_T_MSG
  have hsum : (x + 255 * r) % 256 = (y + 255 * r) % 256 := by
    rw [Nat.add_mod x (255 * r) 256, Nat.add_mod y (255 * r) 256, h]
  have hprod : (99 * (x + 255 * r)) % 256 = (99 * (y + 255 * r)) % 256 := by
    rw [Nat.mul_mod 99 (x + 255 * r) 256, Nat.mul_mod 99 (y + 255 * r) 256, hsum]
  have hrep : 99 * (y + 255 * r) = q + 256 * (32303 * q + 99 * r) := by
    calc 99 * (y + 255 * r) = 99 * ((83531 * q + r) + 255 * r) := by rw [hy]
      _ = _ := by ring
  change (99 * (x + 255 * r)) % 256 = q % 256
  rw [hprod, hrep, Nat.add_mul_mod_self_left]

/-- Either half can be the computed half; only their congruence matters for restoration. -/
theorem authTopRestore_strip {x y : Node} (hy : InMerkle y) (h : x.toNat % 256 = y.toNat % 256) :
    authTopRestore (clearTopQuotient (authTopStrip y).1) (authTopStrip y).2 x = some y := by
  unfold authTopRestore
  rw [show (99 * (x.toNat + 255 * (authTopStrip y).2)) % 256 = (authTopStrip y).1 % 256 from
    topLowByte_strip x.toNat y.toNat h]
  have hq : clearTopQuotient (authTopStrip y).1 + (authTopStrip y).1 % 256 = (authTopStrip y).1 := by
    unfold clearTopQuotient
    omega
  rw [hq]
  exact authTopReconstruct_strip hy

/-- The upper bound is strict, including when the reconstructed integer equals the radix. -/
theorem authTopRestore_eq_none_iff (q0 carry : Nat) (x : Node) :
    authTopRestore q0 carry x = none ↔
      MERKLE_RADIX ≤ (q0 + (99 * (x.toNat + 255 * carry)) % 256) * HMSG_T_MSG + carry := by
  by_cases h : (q0 + (99 * (x.toNat + 255 * carry)) % 256) * HMSG_T_MSG + carry < MERKLE_RADIX
  · simp [authTopRestore, authTopReconstruct, h, Nat.not_le.mpr h]
  · simp [authTopRestore, authTopReconstruct, h, Nat.le_of_not_lt h]

end ShrincsGolfCandidate.M167_2832
