import ShrincsGolfCandidate.Tail7.Security.Weight
import ShrincsGolfCandidate.Bgs4.Security.FiniteTable

/-!
# Tail7 security: the completed signature (package "Complete")

The verifier on a 2,886-byte signature `s` is the parent's verifier on a completed 2,887-byte signature, for
every fixed oracle (`tail7/SECURITY-ROUTE.md` sections 2 and 7, item 1; option B of the attack map, section 4.2).
The parent (`tail8/SPEC.md`) has no pad bit: its 2,887 bytes are 23,096 payload bits, the last 96 of which are
the raw bits of Merkle slot `39` (signature bits `23000..23095`, raw bit `i` = node bit `i`).

* `fill7 s v`: `s`, then signature bits `23088..23095` (raw bits `88..95` of Merkle slot `39`, the last byte)
  set to the eight bits of `v`. `fill7 s 0 = padByte s`. `BIT_PAD = 23096` is one past the last bit, so the
  "pad bit" statements below hold for every 2,887-byte value; they keep the first version's shape.
* `completeCore m s`: the verification prefix. It decodes `padByte s`, runs the parent's checks and every
  query of the verifier up to and including the eight-sibling climb of the top layer, and returns the decoded
  slot-39 node `a38` with the climb's state (`TopCtx`), or `none` on any failure before the top climb.
* `completeM m s`: `completeCore` followed by the completed signature (`completedSig`): `padByte s` on a
  failure, `fill7 s (f7 (merkleNodeOf cur))` otherwise. `complete7 h m s` is its value under `h`.

The decomposition is at the level of `OracleComp`:

* `verifyIdeal7_eq_core`: `verifyIdeal7 (m, pk, s) = completeCore m s >>= tailWith pk (copy7 …)`;
* `verifyIdeal_fill7_eq_core`: `verifyIdeal (m, pk, fill7 s v) = completeCore m s >>= tailWith pk (set7 v …)`;

so under a fixed oracle the two verifications run the same prefix and then one root hash whose last sibling
is the same node (`set7_f7`). Values, query traces, call counts and block counts follow.

Deliverables (the package brief's numbering):
1. `completeM`, `complete7` (with `completeCore`, `completedSig`, `complete7_eq`).
2. `dropByte_complete7`, `getLsbD_complete7_lt`, `getLsbD_complete7_pad`.
3. `evalWithAnswerFn_verifyIdeal7_complete`, `queryTrace_verifyIdeal7_complete`.
4. `calls_completeM_le`, `compBlocks_completeM_le` (`≤ VERIFY_MAX_BLOCKS = 2367`), `calls_verifyIdeal7_complete`,
   `compBlocks_verifyIdeal7_complete`.
5. `NoHdr` (definitionally the `Static` package's `NoHandle`) for `verifyIdeal` on every input, `verifyIdeal7`
   and `completeM`, and the swap invariance `evalWithAnswerFn_swapHash_verifyIdeal`, `…_verifyIdeal7`,
   `…_completeM`, `complete7_swapHash`, with trace and call-count versions.
6. `complete7_ne_of_ne`.
-/

namespace ShrincsGolfCandidate.Tail7.Security

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Tail7

/-! ### Bits of a node: `set7` -/

/-- `x` with node bits `88..95` set to `v`. -/
def set7 (v : BitVec 8) (x : Node) : Node := copy7 ((v.setWidth 129) <<< 88) x

theorem getLsbD_set7 (v : BitVec 8) (x : Node) (i : Nat) :
    (set7 v x).getLsbD i = if 88 ≤ i ∧ i < 96 then v.getLsbD (i - 88) else x.getLsbD i := by
  unfold set7
  rw [getLsbD_copy7]
  split_ifs with h
  · rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    have h1 : i < 129 := by omega
    have h2 : ¬ i < 88 := by omega
    have h3 : i - 88 < 129 := by omega
    simp [h1, h2, h3]
  · rfl

/-- Setting the agreed field to `f7 src` is copying it from `src`. -/
theorem set7_f7 (src x : Node) : set7 (f7 src) x = copy7 src x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [getLsbD_set7, getLsbD_copy7]
  split_ifs with h
  · unfold f7
    rw [BitVec.getLsbD_extractLsb', show 88 + (i - 88) = i by omega]
    have h1 : i - 88 < 8 := by omega
    simp [h1]
  · rfl

/-- A `129`-bit node `lo + hi * 2^k` (`ofParts`): the low `k` bits are `lo`'s, the others `hi`'s. -/
theorem getLsbD_ofParts {k : Nat} (hk : k ≤ 129) (lo : BitVec k) (hi i : Nat) :
    (ofParts lo hi).getLsbD i = if i < k then lo.getLsbD i else (decide (i < 129) && hi.testBit (i - k)) := by
  unfold ofParts
  rw [BitVec.getLsbD_ofNat, show lo.toNat + hi * 2 ^ k = 2 ^ k * hi + lo.toNat by ring,
    Nat.testBit_two_pow_mul_add _ lo.isLt]
  split_ifs with h
  · rw [BitVec.testBit_toNat]
    have h1 : i < 129 := by omega
    simp [h1]
  · rfl

/-- The node the parent's `auth38Reconstruct` builds from the raw bits of `w` and the quotient `q` (the raw
    width is `HMSG_CARRY_RAW_BITS = 96` on this parent; the name keeps the first version's label). -/
theorem getLsbD_raw106 (x : Node) (q i : Nat) :
    (BitVec.ofNat 129 (x.toNat % 2 ^ 96 + q * 2 ^ 96)).getLsbD i =
      if i < 96 then x.getLsbD i else (decide (i < 129) && q.testBit (i - 96)) := by
  rw [BitVec.getLsbD_ofNat, show x.toNat % 2 ^ 96 + q * 2 ^ 96 = 2 ^ 96 * q + x.toNat % 2 ^ 96 by ring,
    Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity))]
  split_ifs with h
  · rw [Nat.testBit_mod_two_pow, BitVec.testBit_toNat]
    have h1 : i < 129 := by omega
    simp [h1, h]
  · rfl

/-- `set7` leaves the bits from `96` up, hence the quotient `auth38Reconstruct` reads, unchanged. -/
theorem set7_toNat_div (v : BitVec 8) (x : Node) :
    (set7 v x).toNat / 2 ^ 96 = x.toNat / 2 ^ 96 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, BitVec.testBit_toNat, BitVec.testBit_toNat,
    getLsbD_set7, if_neg (by omega)]

/-- The parent's reconstruction of slot `39` (`auth[3][8]`) keeps raw bits `0..95` verbatim, and its
    acceptance test does not read bits `88..95`. -/
theorem auth38Reconstruct_set7 (v : BitVec 8) (w : Node) (carry : Nat) :
    auth38Reconstruct (set7 v w) carry = (auth38Reconstruct w carry).map (set7 v) := by
  unfold auth38Reconstruct
  dsimp only
  rw [show HMSG_CARRY_RAW_BITS = 96 from rfl, set7_toNat_div]
  split_ifs with hq
  · simp only [Option.map, Option.some.injEq]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [getLsbD_raw106, getLsbD_set7]
    by_cases h1 : 88 ≤ i ∧ i < 96
    · simp [h1]
    · by_cases h2 : i < 96 <;> simp [h2]
  · rfl

/-! ### The completed 2,887-byte signature -/

/-- `s`, then signature bits `8 * 2886 .. 8 * 2886 + 7` (raw bits `88..95` of Merkle slot `39`, the parent's
    last byte) from `v`. -/
def fill7 (s : Bytes S7_BYTES) (v : BitVec 8) : Bytes S_BYTES :=
  padByte s ||| ((v.setWidth (8 * S_BYTES)) <<< (8 * S7_BYTES))

theorem getLsbD_fill7 (s : Bytes S7_BYTES) (v : BitVec 8) (i : Nat) :
    (fill7 s v).getLsbD i = if i < 8 * S7_BYTES then s.getLsbD i else v.getLsbD (i - 8 * S7_BYTES) := by
  have e1 : S7_BYTES = 2886 := rfl
  have e2 : S_BYTES = 2887 := rfl
  unfold fill7
  rw [BitVec.getLsbD_or, getLsbD_padByte, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  split_ifs with h
  · have h' : i < 8 * S_BYTES := by omega
    simp [h, h']
  · rw [BitVec.getLsbD_of_ge s i (by omega)]
    by_cases h2 : i < 8 * S_BYTES
    · have h3 : i - 8 * S7_BYTES < 8 * S_BYTES := by omega
      simp [h, h2, h3]
    · rw [BitVec.getLsbD_of_ge v _ (by omega)]
      simp [h2]

theorem dropByte_fill7 (s : Bytes S7_BYTES) (v : BitVec 8) : dropByte (fill7 s v) = s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_dropByte, getLsbD_fill7, if_pos hi]
  simp [hi]

theorem fill7_zero (s : Bytes S7_BYTES) : fill7 s 0 = padByte s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [getLsbD_fill7, getLsbD_padByte]
  split_ifs with h
  · rfl
  · rw [BitVec.getLsbD_of_ge s i (by omega)]
    simp

/-- The parent's "pad bit" `BIT_PAD = 23096` of a completed signature is zero: on this parent it is one past
    the last bit of a 2,887-byte value (`PAD_BITS = 0`), so the statement holds for every value. -/
theorem getLsbD_fill7_pad (s : Bytes S7_BYTES) (v : BitVec 8) : (fill7 s v).getLsbD BIT_PAD = false :=
  BitVec.getLsbD_of_ge _ _ (by decide)

theorem getLsbD_padByte_pad (s : Bytes S7_BYTES) : (padByte s).getLsbD BIT_PAD = false := by
  rw [← fill7_zero]; exact getLsbD_fill7_pad s 0

/-! ### Decoding a completed signature -/

/-- Merkle slot `39` of `p` with bits `88..95` set to `v`. -/
def setM39 (v : BitVec 8) (p : ParsedSig) : ParsedSig :=
  withAuth38 p (set7 v (p.merkle ⟨HMSG_CARRY_SLOT, by decide⟩))

theorem setM39_r (v : BitVec 8) (p : ParsedSig) : (setM39 v p).r = p.r := rfl

theorem setM39_merkle39 (v : BitVec 8) (p : ParsedSig) (hk : HMSG_CARRY_SLOT < MERKLE_SLOTS) :
    (setM39 v p).merkle ⟨HMSG_CARRY_SLOT, hk⟩ = set7 v (p.merkle ⟨HMSG_CARRY_SLOT, hk⟩) := by
  simp [setM39, withAuth38]

theorem withAuth38_withAuth38 (p : ParsedSig) (a b : Node) :
    withAuth38 (withAuth38 p a) b = withAuth38 p b := by
  apply ParsedSig.ext'
  · rfl
  · rfl
  · rfl
  · rfl
  funext k
  simp only [withAuth38]
  split_ifs <;> rfl

theorem withAuth38_setM39 (v : BitVec 8) (p : ParsedSig) (a : Node) :
    withAuth38 (setM39 v p) a = withAuth38 p a :=
  withAuth38_withAuth38 p _ a

theorem merkleBitOff_succ (k : Nat) : merkleBitOff (k + 1) = merkleBitOff k + merkleRawBits k := by
  unfold merkleBitOff
  rw [List.range_succ, List.map_append, List.sum_append]
  simp [Nat.add_assoc]

theorem merkleBitOff_mono {a b : Nat} (hab : a ≤ b) : merkleBitOff a ≤ merkleBitOff b := by
  induction b with
  | zero => rw [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · rw [merkleBitOff_succ]; have := ih (by omega); omega

/-- Every Merkle slot but `39` ends at or before bit `23000` (`merkleBitOff 39`). -/
theorem merkle_end_le (k : Nat) (hk : k < HMSG_CARRY_SLOT) :
    merkleBitOff k + merkleRawBits k ≤ 23000 := by
  rw [← merkleBitOff_succ]
  have h39 : merkleBitOff 39 = 23000 := by decide
  rw [← h39]
  exact merkleBitOff_mono (by unfold HMSG_CARRY_SLOT at hk; omega)

/-- Slot `39` of the completed signature is slot `39` of `padByte s` with bits `88..95` set to `v`. -/
theorem ofParts_fill7_slot39 (s : Bytes S7_BYTES) (v : BitVec 8) {off w : Nat} (hoff : off = 23000)
    (hw : w = 96) (hi : Nat) :
    ofParts ((fill7 s v).extractLsb' off w) hi = set7 v (ofParts ((padByte s).extractLsb' off w) hi) := by
  subst hoff hw
  have hS : 8 * S7_BYTES = 23088 := rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [getLsbD_set7, getLsbD_ofParts (by norm_num), getLsbD_ofParts (by norm_num)]
  by_cases h1 : i < 88
  · have hn : ¬ (88 ≤ i ∧ i < 96) := by omega
    have h96 : i < 96 := by omega
    rw [if_neg hn, if_pos h96, if_pos h96, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
      getLsbD_fill7, getLsbD_padByte, if_pos (by omega)]
  · by_cases h2 : i < 96
    · have hy : 88 ≤ i ∧ i < 96 := ⟨by omega, h2⟩
      rw [if_pos hy, if_pos h2, BitVec.getLsbD_extractLsb', getLsbD_fill7, if_neg (by omega),
        show 23000 + i - 8 * S7_BYTES = i - 88 by omega]
      simp [h2]
    · have hn : ¬ (88 ≤ i ∧ i < 96) := by omega
      rw [if_neg hn, if_neg h2, if_neg h2]

/-- Decoding the completed signature gives the decoding of `padByte s` with slot `39`'s raw bits
    `88..95` set to `v`; nothing else changes, and one decoding fails exactly when the other does. -/
theorem decodeSig_fill7 (s : Bytes S7_BYTES) (v : BitVec 8) :
    decodeSig (fill7 s v) = (decodeSig (padByte s)).map (setM39 v) := by
  have hS : 8 * S7_BYTES = 23088 := rfl
  have hlo : ∀ i, i < 8 * S7_BYTES → (fill7 s v).getLsbD i = (padByte s).getLsbD i := by
    intro i hi; rw [getLsbD_fill7, if_pos hi, getLsbD_padByte]
  have hext : ∀ a b, a + b ≤ 8 * S7_BYTES →
      (fill7 s v).extractLsb' a b = (padByte s).extractLsb' a b := by
    intro a b hab
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', hlo _ (by omega)]
  unfold decodeSig
  rw [getLsbD_fill7_pad, getLsbD_padByte_pad, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true,
    hext 0 1243 (by omega)]
  rcases hds : ShrincsGolfCandidate.Bgs4.Security.WaveD.FracCodec.decodeChecked smallRadices ((padByte s).extractLsb' 0 1243).toNat with _ | ds
  · rfl
  · rw [Option.map_some]
    refine congrArg some ?_
    apply ParsedSig.ext'
    · exact hext 2671 94 (by omega)
    · rfl
    · funext k
      have hk := k.isLt
      unfold STEP1_SLOTS at hk
      exact congrArg (fun x => slotOfParts x _) (hext _ _ (by omega))
    · funext k
      have hk := k.isLt
      unfold CHAIN_SLOTS at hk
      exact congrArg (fun x => chainOfParts x _) (hext _ _ (by omega))
    · funext k
      simp only [setM39, withAuth38]
      by_cases hk : k.val = HMSG_CARRY_SLOT
      · rw [if_pos hk]
        have hk' : k = ⟨HMSG_CARRY_SLOT, by decide⟩ := Fin.ext hk
        subst hk'
        exact ofParts_fill7_slot39 s v (by decide) (by decide) _
      · rw [if_neg hk]
        have hlt : k.val < HMSG_CARRY_SLOT := by
          have := k.isLt; unfold MERKLE_SLOTS at this; unfold HMSG_CARRY_SLOT at hk ⊢; omega
        have hend := merkle_end_le k.val hlt
        exact congrArg (fun x => ofParts x _) (hext _ _ (by omega))

/-! ### The verifier's hypertree loop up to the top layer's last climb step -/

/-- State after the top layer's climb over its first `htHeight 3 - 1 = 8` siblings: the layer-3 tree and
    leaf, and the on-path root child's raw answer `cur`. -/
structure TopCtx where
  tree : Nat
  leaf : Nat
  cur : BitVec 256

/-- What the loop reads of a layer's auth list before the top layer's last climb step: the whole list on a
    merged layer, the first `htHeight l - 1` siblings on the top layer. -/
def authPre (p : ParsedSig) (l : Nat) : List Node :=
  if htMerged l then htAuthOf p l else (htAuthOf p l).take (htHeight l - 1)

/-- The parent's `verifyHtLoop` (and Tail7's `verifyHtLoop7`) stopped after the top layer's climb over its
    first `htHeight l - 1` siblings, on given counters, auth lists, step-1 nodes and other chains. -/
def verifyHtPreA (ctrs : Fin D_LAYERS → Nat) (authF : Nat → List Node) (s1F : Nat → Node)
    (othF : Nat → List Node) : Nat → Nat → Node × Node → OracleComp HashSpec (Option TopCtx)
  | 0, _, _ => pure none
  | rem + 1, remPos, cur => do
      let l := D_LAYERS - (rem + 1)
      let hl := htHeight l
      let leaf := remPos % 2 ^ hl
      let tree := remPos / 2 ^ hl
      let ctrL := ctrs ⟨l, by dsimp only [l]; unfold D_LAYERS; omega⟩
      let wAns ← hQuery (wireHWots l tree leaf ctrL cur.1 cur.2)
      match decodeHWotsCarry l wAns with
      | none => pure none
      | some (vHt, carry) => do
          let rawAuth := authF l
          match auth0Reconstruct l (rawAuth.getD 0 0) carry with
          | none => pure none
          | some auth0 => do
              let chains := reconstructWotsChains l vHt (s1F l) (othF l)
              let leafAns ← verifyLeafM l tree leaf (htVf vHt) chains
              let auth := auth0 :: rawAuth.tail
              if htMerged l then do
                let top ← authClimbM l tree 0 leaf (auth.take (hl - 1)) leafAns
                verifyHtPreA ctrs authF s1F othF rem tree
                  (mergedChildren (leaf / 2 ^ (hl - 1)) top (auth.getD (hl - 1) 0))
              else do
                let top ← authClimbM l tree 0 leaf (auth.take (hl - 1)) leafAns
                pure (some ⟨tree, leaf, top⟩)

/-- The verification prefix of the hypertree loop on a parsed signature. -/
def verifyHtPre (p : ParsedSig) : Nat → Nat → Node × Node → OracleComp HashSpec (Option TopCtx) :=
  verifyHtPreA p.ctrsHt (authPre p) (htStep1Of p) (htOthersOf p)

/-- The last top-layer sibling stored in `p` (`auth[3][8]`). -/
def lastOf (p : ParsedSig) : Node := (htAuthOf p 3).getD (htHeight 3 - 1) 0

/-- The top layer's last climb step with sibling `sib`: the root hash. -/
def finishTop (sib : Node) (t : TopCtx) : OracleComp HashSpec (BitVec 256) :=
  authClimbM 3 t.tree (htHeight 3 - 1) (t.leaf / 2 ^ (htHeight 3 - 1)) [sib] t.cur

def finishOpt (sibF : TopCtx → Node) : Option TopCtx → OracleComp HashSpec (Option (BitVec 256))
  | none => pure none
  | some t => finishTop (sibF t) t >>= fun top => pure (some top)

theorem exists_list9 {α : Type} (L : List α) (h : L.length = 9) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 : α, L = [a0, a1, a2, a3, a4, a5, a6, a7, a8] := by
  rcases L with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ |
    ⟨a9, L⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at h <;>
    first | omega | exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩

theorem htAuthOf_withAuth38_of_ge (p : ParsedSig) (a : Node) {l : Nat} (hl : 4 ≤ l) :
    htAuthOf (withAuth38 p a) l = htAuthOf p l := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 4 := ⟨l - 4, by omega⟩
  have hb : htAuthBase (k + 4) = 40 := rfl
  have h40 : MERKLE_SLOTS = 40 := rfl
  unfold htAuthOf
  apply List.map_congr_left
  intro i _
  split_ifs <;> first | rfl | (exfalso; omega)

theorem authPre_withAuth38 (p : ParsedSig) (a : Node) : authPre (withAuth38 p a) = authPre p := by
  funext l
  unfold authPre
  by_cases hm : htMerged l = true
  · rw [if_pos hm, if_pos hm]
    exact htAuthOf_withAuth38_lt3 p a (by unfold htMerged at hm; exact of_decide_eq_true hm)
  · rw [if_neg hm, if_neg hm]
    have hl : 3 ≤ l := by unfold htMerged at hm; simp at hm; omega
    rcases Nat.eq_or_lt_of_le hl with rfl | hlt
    · rw [htAuthOf_withAuth38_3]
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, he⟩ := exists_list9 (htAuthOf p 3) (length_htAuthOf p 3)
      rw [he]
      rfl
    · rw [htAuthOf_withAuth38_of_ge p a (by omega)]

/-- The prefix does not read Merkle slot `39`. -/
theorem verifyHtPre_withAuth38 (p : ParsedSig) (a : Node) : verifyHtPre (withAuth38 p a) = verifyHtPre p := by
  unfold verifyHtPre
  rw [authPre_withAuth38]
  rfl

theorem lastOf_withAuth38 (p : ParsedSig) (a : Node) : lastOf (withAuth38 p a) = a := by
  unfold lastOf
  rw [htAuthOf_withAuth38_3]
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, he⟩ := exists_list9 (htAuthOf p 3) (length_htAuthOf p 3)
  rw [he]
  rfl

theorem getD_authPre_zero (p : ParsedSig) (l : Nat) : (authPre p l).getD 0 0 = (htAuthOf p l).getD 0 0 := by
  unfold authPre
  split_ifs
  · rfl
  · have hpos : 2 ≤ htHeight l := by unfold htHeight; split <;> omega
    rw [show htHeight l - 1 = (htHeight l - 2) + 1 by omega]
    rcases htAuthOf p l with _ | ⟨x, xs⟩ <;> rfl

theorem authPre_of_merged (p : ParsedSig) {l : Nat} (hm : htMerged l = true) : authPre p l = htAuthOf p l := by
  unfold authPre; rw [if_pos hm]

/-- The parent's top-layer branch is the prefix followed by `finishTop` with the stored last sibling. -/
theorem topStepP (q : ParsedSig) {l : Nat} (hl : l = 3) (tree leaf : Nat) (auth0 : Node)
    (leafAns : BitVec 256) :
    (authClimbM l tree 0 leaf (auth0 :: (htAuthOf q l).tail) leafAns >>= fun top => pure (some top)) =
      (authClimbM l tree 0 leaf ((auth0 :: (authPre q l).tail).take (htHeight l - 1)) leafAns >>=
        fun top => pure (some (⟨tree, leaf, top⟩ : TopCtx))) >>= finishOpt (fun _ => lastOf q) := by
  subst hl
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, he⟩ := exists_list9 (htAuthOf q 3) (length_htAuthOf q 3)
  have hpre : authPre q 3 = (htAuthOf q 3).take 8 := by unfold authPre; rw [if_neg (by decide)]; rfl
  have hlast : lastOf q = a8 := by unfold lastOf; rw [he]; rfl
  rw [hpre, hlast, he]
  have hs : auth0 :: [a0, a1, a2, a3, a4, a5, a6, a7, a8].tail = [auth0, a1, a2, a3, a4, a5, a6, a7] ++ [a8] :=
    rfl
  have ht : (auth0 :: ([a0, a1, a2, a3, a4, a5, a6, a7, a8].take 8).tail).take (htHeight 3 - 1) =
      [auth0, a1, a2, a3, a4, a5, a6, a7] := rfl
  rw [hs, ht, authClimbM_append, bind_assoc, bind_assoc]
  refine bind_congr fun c => ?_
  simp only [pure_bind, finishOpt, finishTop]
  rfl

/-- Tail7's top-layer branch is the prefix followed by `finishTop` with the last sibling completed by `copy7`. -/
theorem topStep7 (q : ParsedSig) {l : Nat} (hl : l = 3) (tree leaf : Nat) (auth0 : Node)
    (leafAns : BitVec 256) :
    (topClimb7 l tree leaf (auth0 :: (htAuthOf q l).tail) leafAns >>= fun top => pure (some top)) =
      (authClimbM l tree 0 leaf ((auth0 :: (authPre q l).tail).take (htHeight l - 1)) leafAns >>=
        fun top => pure (some (⟨tree, leaf, top⟩ : TopCtx))) >>=
          finishOpt (fun t => copy7 (merkleNodeOf t.cur) (lastOf q)) := by
  subst hl
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, he⟩ := exists_list9 (htAuthOf q 3) (length_htAuthOf q 3)
  have hpre : authPre q 3 = (htAuthOf q 3).take 8 := by unfold authPre; rw [if_neg (by decide)]; rfl
  have hlast : lastOf q = a8 := by unfold lastOf; rw [he]; rfl
  rw [topClimb7_eq, hpre, hlast, he]
  have ht1 : (auth0 :: [a0, a1, a2, a3, a4, a5, a6, a7, a8].tail).take (htHeight 3 - 1) =
      [auth0, a1, a2, a3, a4, a5, a6, a7] := rfl
  have ht2 : (auth0 :: ([a0, a1, a2, a3, a4, a5, a6, a7, a8].take 8).tail).take (htHeight 3 - 1) =
      [auth0, a1, a2, a3, a4, a5, a6, a7] := rfl
  have hg : (auth0 :: [a0, a1, a2, a3, a4, a5, a6, a7, a8].tail).getD (htHeight 3 - 1) 0 = a8 := rfl
  rw [ht1, ht2, hg, bind_assoc, bind_assoc]
  refine bind_congr fun c => ?_
  simp only [pure_bind, finishOpt, finishTop]

/-- The parent's hypertree loop is the prefix followed by the root hash with the stored last sibling. -/
theorem verifyHtLoop_eq_pre (q : ParsedSig) :
    ∀ rem remPos cur, rem ≤ D_LAYERS →
      verifyHtLoop q rem remPos cur = verifyHtPre q rem remPos cur >>= finishOpt (fun _ => lastOf q) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [verifyHtLoop, verifyHtPre, verifyHtPreA, finishOpt]
  | succ rem ih =>
    intro remPos cur hrem
    simp only [verifyHtLoop, verifyHtPre, verifyHtPreA, bind_assoc]
    refine bind_congr fun wAns => ?_
    rcases hw : decodeHWotsCarry (D_LAYERS - (rem + 1)) wAns with _ | ⟨vHt, carry⟩
    · simp [finishOpt]
    · simp only []
      rw [getD_authPre_zero]
      rcases ha : auth0Reconstruct (D_LAYERS - (rem + 1)) ((htAuthOf q (D_LAYERS - (rem + 1))).getD 0 0)
          carry with _ | auth0
      · simp [finishOpt]
      · simp only [bind_assoc]
        refine bind_congr fun leafAns => ?_
        by_cases hm : htMerged (D_LAYERS - (rem + 1)) = true
        · rw [if_pos hm, if_pos hm, authPre_of_merged q hm, bind_assoc]
          refine bind_congr fun top => ?_
          exact ih _ _ (by omega)
        · rw [if_neg hm, if_neg hm]
          have hr0 : rem = 0 := by unfold htMerged D_LAYERS at hm; simp at hm; unfold D_LAYERS at hrem; omega
          subst hr0
          exact topStepP q rfl _ _ _ _

/-- Tail7's hypertree loop is the prefix followed by the root hash with the last sibling completed. -/
theorem verifyHtLoop7_eq_pre (q : ParsedSig) :
    ∀ rem remPos cur, rem ≤ D_LAYERS →
      verifyHtLoop7 q rem remPos cur =
        verifyHtPre q rem remPos cur >>= finishOpt (fun t => copy7 (merkleNodeOf t.cur) (lastOf q)) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [verifyHtLoop7, verifyHtPre, verifyHtPreA, finishOpt]
  | succ rem ih =>
    intro remPos cur hrem
    simp only [verifyHtLoop7, verifyHtPre, verifyHtPreA, bind_assoc]
    refine bind_congr fun wAns => ?_
    rcases hw : decodeHWotsCarry (D_LAYERS - (rem + 1)) wAns with _ | ⟨vHt, carry⟩
    · simp [finishOpt]
    · simp only []
      rw [getD_authPre_zero]
      rcases ha : auth0Reconstruct (D_LAYERS - (rem + 1)) ((htAuthOf q (D_LAYERS - (rem + 1))).getD 0 0)
          carry with _ | auth0
      · simp [finishOpt]
      · simp only [bind_assoc]
        refine bind_congr fun leafAns => ?_
        by_cases hm : htMerged (D_LAYERS - (rem + 1)) = true
        · rw [if_pos hm, if_pos hm, authPre_of_merged q hm, bind_assoc]
          refine bind_congr fun top => ?_
          exact ih _ _ (by omega)
        · rw [if_neg hm, if_neg hm]
          have hr0 : rem = 0 := by unfold htMerged D_LAYERS at hm; simp at hm; unfold D_LAYERS at hrem; omega
          subst hr0
          exact topStep7 q rfl _ _ _ _

/-! ### The verification prefix and the completed signature (deliverable 1) -/

/-- The verification prefix: decode `padByte sig`, run the parent's checks and every query of the verifier
    up to and including the top layer's climb over its first eight siblings. Returns the slot-39 node
    `a38` reconstructed with the message-hash carry, and the climb's state; `none` on any failure before
    the top layer's last climb step. -/
def completeCore (msg : Message) (sig : Bytes S7_BYTES) : OracleComp HashSpec (Option (Node × TopCtx)) :=
  match decodeSig (padByte sig) with
  | none => pure none
  | some p => do
      let hAns ← hQuery (wireHMsg p.r msg)
      match decodeHMsgCarry hAns with
      | none => pure none
      | some (gd, carryMsg) =>
          match auth38Reconstruct (p.merkle ⟨HMSG_CARRY_SLOT, by decide⟩) carryMsg with
          | none => pure none
          | some a38 => do
              let children ← bgsVerifyFtsM gd (bgsNodesOf (withAuth38 p a38))
              let r ← verifyHtPre (withAuth38 p a38) D_LAYERS gd.pos.toNat children
              pure (r.map fun t => (a38, t))

/-- The completed signature from the prefix's result: `padByte s` on a failure, otherwise `s` with bits
    `23088..23095` set to bits `88..95` of the computed on-path root child. -/
def completedSig (s : Bytes S7_BYTES) : Option (Node × TopCtx) → Bytes S_BYTES
  | none => padByte s
  | some (_, t) => fill7 s (f7 (merkleNodeOf t.cur))

/-- The completion program: the verification prefix, then the completed signature. -/
def completeM (m : Message) (s : Bytes S7_BYTES) : OracleComp HashSpec (Bytes S_BYTES) :=
  completeCore m s >>= fun r => pure (completedSig s r)

/-- The completed signature under a fixed oracle. -/
def complete7 (h : Hash) (m : Message) (s : Bytes S7_BYTES) : Bytes S_BYTES :=
  evalWithAnswerFn h (completeM m s)

theorem complete7_eq (h : Hash) (m : Message) (s : Bytes S7_BYTES) :
    complete7 h m s = completedSig s (evalWithAnswerFn h (completeCore m s)) := by
  unfold complete7 completeM
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

/-- The verifier's last step after the prefix: the root hash with last sibling `sibF a38 t`, then the
    public-key test. -/
def tailWith (pk : PublicKey) (sibF : Node → TopCtx → Node) :
    Option (Node × TopCtx) → OracleComp HashSpec (Option Unit)
  | none => pure none
  | some (a38, t) => finishTop (sibF a38 t) t >>= fun top =>
      if pkRootOf top = pk then pure (some ()) else pure none

/-! ### The two verifiers through the prefix -/

/-- Tail7's verifier is the prefix followed by the root hash whose last sibling is the stored one with bits
    `88..95` copied from the computed child. -/
theorem verifyIdeal7_eq_core (m : Message) (pk : PublicKey) (s : Bytes S7_BYTES) :
    verifyIdeal7 (m, pk, s) =
      completeCore m s >>= tailWith pk (fun a38 t => copy7 (merkleNodeOf t.cur) a38) := by
  unfold verifyIdeal7 completeCore
  dsimp only
  rcases hd : decodeSig (padByte s) with _ | p
  · simp [tailWith]
  · simp only [bind_assoc]
    refine bind_congr fun hAns => ?_
    rcases hc : decodeHMsgCarry hAns with _ | ⟨gd, carryMsg⟩
    · simp [tailWith]
    · simp only []
      rcases ha : auth38Reconstruct (p.merkle ⟨HMSG_CARRY_SLOT, by decide⟩) carryMsg with _ | a38
      · simp [tailWith]
      · simp only [bind_assoc]
        refine bind_congr fun children => ?_
        rw [verifyHtLoop7_eq_pre _ _ _ _ le_rfl, bind_assoc]
        refine bind_congr fun r => ?_
        rcases r with _ | t
        · simp [finishOpt, tailWith]
        · simp [finishOpt, tailWith, lastOf_withAuth38]

/-- The parent's verifier on `fill7 s v` is the same prefix followed by the root hash whose last sibling is
    the stored one with bits `88..95` set to `v`. -/
theorem verifyIdeal_fill7_eq_core (m : Message) (pk : PublicKey) (s : Bytes S7_BYTES) (v : BitVec 8) :
    verifyIdeal (m, pk, fill7 s v) = completeCore m s >>= tailWith pk (fun a38 _ => set7 v a38) := by
  unfold verifyIdeal completeCore
  dsimp only
  rw [decodeSig_fill7]
  rcases hd : decodeSig (padByte s) with _ | p
  · simp [tailWith]
  · simp only [Option.map_some, bind_assoc, setM39_r]
    refine bind_congr fun hAns => ?_
    rcases hc : decodeHMsgCarry hAns with _ | ⟨gd, carryMsg⟩
    · simp [tailWith]
    · simp only []
      rw [setM39_merkle39, auth38Reconstruct_set7]
      rcases ha : auth38Reconstruct (p.merkle ⟨HMSG_CARRY_SLOT, by decide⟩) carryMsg with _ | a38
      · simp [tailWith]
      · simp only [Option.map_some, bind_assoc, withAuth38_setM39, bgsNodesOf_withAuth38]
        refine bind_congr fun children => ?_
        rw [verifyHtLoop_eq_pre _ _ _ _ le_rfl, bind_assoc]
        simp only [verifyHtPre_withAuth38]
        refine bind_congr fun r => ?_
        rcases r with _ | t
        · simp [finishOpt, tailWith]
        · simp [finishOpt, tailWith, lastOf_withAuth38]

/-! ### Deliverable 2: completion touches only the last byte -/

theorem dropByte_completedSig (s : Bytes S7_BYTES) (r : Option (Node × TopCtx)) :
    dropByte (completedSig s r) = s := by
  rcases r with _ | ⟨_, t⟩
  · exact dropByte_padByte s
  · exact dropByte_fill7 s _

theorem dropByte_complete7 (h : Hash) (m : Message) (s : Bytes S7_BYTES) : dropByte (complete7 h m s) = s := by
  rw [complete7_eq]; exact dropByte_completedSig s _

/-- The completed signature agrees with `s` on its `8 * 2886` bits. -/
theorem getLsbD_complete7_lt (h : Hash) (m : Message) (s : Bytes S7_BYTES) {i : Nat} (hi : i < 8 * S7_BYTES) :
    (complete7 h m s).getLsbD i = s.getLsbD i := by
  have := congrArg (fun x => x.getLsbD i) (dropByte_complete7 h m s)
  simp only [getLsbD_dropByte, hi, decide_true, Bool.true_and] at this
  exact this

/-- The parent's "pad bit" `BIT_PAD = 23096` of the completed signature is zero (one past its last bit on this
    parent, so true of every 2,887-byte value; the first version's shape is kept). -/
theorem getLsbD_complete7_pad (h : Hash) (m : Message) (s : Bytes S7_BYTES) :
    (complete7 h m s).getLsbD BIT_PAD = false := by
  rw [complete7_eq]
  rcases evalWithAnswerFn h (completeCore m s) with _ | ⟨_, t⟩
  · exact getLsbD_padByte_pad s
  · exact getLsbD_fill7_pad s _

/-! ### Deliverable 3: Tail7's verifier is the parent's on the completed signature -/

theorem evalWithAnswerFn_verifyIdeal7_complete (h : Hash) (m : Message) (pk : PublicKey) (s : Bytes S7_BYTES) :
    evalWithAnswerFn h (verifyIdeal7 (m, pk, s)) = evalWithAnswerFn h (verifyIdeal (m, pk, complete7 h m s)) := by
  rw [complete7_eq]
  rcases hr : evalWithAnswerFn h (completeCore m s) with _ | ⟨a38, t⟩
  · show _ = evalWithAnswerFn h (verifyIdeal (m, pk, padByte s))
    rw [← fill7_zero s, verifyIdeal_fill7_eq_core, verifyIdeal7_eq_core, evalWithAnswerFn_bind,
      evalWithAnswerFn_bind, hr]
    rfl
  · show _ = evalWithAnswerFn h (verifyIdeal (m, pk, fill7 s (f7 (merkleNodeOf t.cur))))
    rw [verifyIdeal_fill7_eq_core, verifyIdeal7_eq_core, evalWithAnswerFn_bind, evalWithAnswerFn_bind, hr]
    simp only [tailWith, set7_f7]

/-- Same queries, in the same order. -/
theorem queryTrace_verifyIdeal7_complete (h : Hash) (m : Message) (pk : PublicKey) (s : Bytes S7_BYTES) :
    queryTrace h (verifyIdeal7 (m, pk, s)) = queryTrace h (verifyIdeal (m, pk, complete7 h m s)) := by
  rw [complete7_eq]
  rcases hr : evalWithAnswerFn h (completeCore m s) with _ | ⟨a38, t⟩
  · show _ = queryTrace h (verifyIdeal (m, pk, padByte s))
    rw [← fill7_zero s, verifyIdeal_fill7_eq_core, verifyIdeal7_eq_core, queryTrace_bind, queryTrace_bind, hr]
    rfl
  · show _ = queryTrace h (verifyIdeal (m, pk, fill7 s (f7 (merkleNodeOf t.cur))))
    rw [verifyIdeal_fill7_eq_core, verifyIdeal7_eq_core, queryTrace_bind, queryTrace_bind, hr]
    simp only [tailWith, set7_f7]

/-! ### Deliverable 4: counts -/

theorem calls_verifyIdeal7_complete (h : Hash) (m : Message) (pk : PublicKey) (s : Bytes S7_BYTES) :
    calls h (verifyIdeal7 (m, pk, s)) = calls h (verifyIdeal (m, pk, complete7 h m s)) := by
  rw [complete7_eq]
  rcases hr : evalWithAnswerFn h (completeCore m s) with _ | ⟨a38, t⟩
  · show _ = calls h (verifyIdeal (m, pk, padByte s))
    rw [← fill7_zero s, verifyIdeal_fill7_eq_core, verifyIdeal7_eq_core, calls_bind, calls_bind, hr]
    rfl
  · show _ = calls h (verifyIdeal (m, pk, fill7 s (f7 (merkleNodeOf t.cur))))
    rw [verifyIdeal_fill7_eq_core, verifyIdeal7_eq_core, calls_bind, calls_bind, hr]
    simp only [tailWith, set7_f7]

theorem compBlocks_verifyIdeal7_complete (h : Hash) (m : Message) (pk : PublicKey) (s : Bytes S7_BYTES) :
    compBlocks h (verifyIdeal7 (m, pk, s)) = compBlocks h (verifyIdeal (m, pk, complete7 h m s)) := by
  rw [complete7_eq]
  rcases hr : evalWithAnswerFn h (completeCore m s) with _ | ⟨a38, t⟩
  · show _ = compBlocks h (verifyIdeal (m, pk, padByte s))
    rw [← fill7_zero s, verifyIdeal_fill7_eq_core, verifyIdeal7_eq_core, compBlocks_bind, compBlocks_bind, hr]
    rfl
  · show _ = compBlocks h (verifyIdeal (m, pk, fill7 s (f7 (merkleNodeOf t.cur))))
    rw [verifyIdeal_fill7_eq_core, verifyIdeal7_eq_core, compBlocks_bind, compBlocks_bind, hr]
    simp only [tailWith, set7_f7]

/-- Each raw hash call costs at least one compression block. -/
private theorem calls_le_compBlocks (h : Hash) {α : Type} (p : OracleComp HashSpec α) : calls h p ≤ compBlocks h p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    change 1 + calls h (k (h q)) ≤ q.blocks + compBlocks h (k (h q))
    have := ih (h q)
    have hb : 1 ≤ q.blocks := by unfold Query.blocks; omega
    omega

theorem compBlocks_completeM_le_verifyIdeal7 (h : Hash) (m : Message) (pk : PublicKey) (s : Bytes S7_BYTES) :
    compBlocks h (completeM m s) ≤ compBlocks h (verifyIdeal7 (m, pk, s)) := by
  unfold completeM
  rw [verifyIdeal7_eq_core, compBlocks_bind, compBlocks_bind, compBlocks_pure]
  omega

theorem calls_completeM_le_verifyIdeal7 (h : Hash) (m : Message) (pk : PublicKey) (s : Bytes S7_BYTES) :
    calls h (completeM m s) ≤ calls h (verifyIdeal7 (m, pk, s)) := by
  unfold completeM
  rw [verifyIdeal7_eq_core, calls_bind, calls_bind, calls_pure]
  omega

/-- The completion costs at most the verifier's `2,367` blocks. -/
theorem compBlocks_completeM_le (h : Hash) (m : Message) (s : Bytes S7_BYTES) :
    compBlocks h (completeM m s) ≤ VERIFY_MAX_BLOCKS :=
  (compBlocks_completeM_le_verifyIdeal7 h m 0 s).trans (compBlocks_verifyIdeal7_le h (m, 0, s))

/-- The completion makes at most `2,367` raw hash calls. -/
theorem calls_completeM_le (h : Hash) (m : Message) (s : Bytes S7_BYTES) :
    calls h (completeM m s) ≤ VERIFY_MAX_BLOCKS :=
  (calls_le_compBlocks h _).trans (compBlocks_completeM_le h m s)

/-! ### Deliverable 6: freshness transfer -/

theorem complete7_ne_of_ne (h : Hash) (m : Message) {s : Bytes S7_BYTES} {t : Bytes S_BYTES}
    (hne : s ≠ dropByte t) : complete7 h m s ≠ t := by
  intro heq
  apply hne
  rw [← heq, dropByte_complete7]

/-! ### Deliverable 5: no verification query has the handle's header

`NoHdr oa`: every query on every branch of `oa` lacks the handle's header (`HandleHdr`, `Weight.lean`). `OnlyQ`
has the same body as the parent's `Budgets.OnlyQueries` (`BudgetsInfra.lean`), so `NoHdr oa` is definitionally
the `Static` package's `NoHandle oa` (`StaticSwap.lean`); it is restated here so that this file depends on
neither (`StaticSwap.lean` did not compile when this package was built, and `BudgetsInfra` imports the
machine images). The header lemmas below are private copies of `StaticSwap.lean` section 1.

The only node frames at layer `3` are the top climb's; at height field `5` its node index is `leaf / 64 ≤ 6`
because the layer-3 leaf is below `416` (`goodDigest_leaf3_lt`); every other frame has another tag, kind or
layer field. -/

/-- Every query on every branch of `oa` satisfies `P` (the parent's `Budgets.OnlyQueries`, restated). -/
def OnlyQ (P : Query → Prop) {α : Type} (oa : OracleComp HashSpec α) : Prop :=
  OracleComp.construct (fun _ => True) (fun q _ next => P q ∧ ∀ u, next u) oa

/-- No query on any branch of `oa` has the handle's header. -/
abbrev NoHdr {α : Type} (oa : OracleComp HashSpec α) : Prop :=
  OnlyQ (fun q => ¬ HandleHdr q) oa

theorem onlyQ_pure (P : Query → Prop) {α : Type} (a : α) : OnlyQ P (pure a : OracleComp HashSpec α) := trivial

theorem onlyQ_hQuery (P : Query → Prop) (q : Query) : OnlyQ P (hQuery q) ↔ P q := by
  change (P q ∧ ∀ _ : BitVec 256, True) ↔ P q
  simp

theorem onlyQ_bind {P : Query → Prop} {α β : Type} {oa : OracleComp HashSpec α}
    {f : α → OracleComp HashSpec β} (hoa : OnlyQ P oa) (hf : ∀ a, OnlyQ P (f a)) : OnlyQ P (oa >>= f) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using hf a
  | query_bind q k ih =>
    rw [bind_assoc]
    exact ⟨hoa.1, fun u => ih u (hoa.2 u)⟩

theorem evalWithAnswerFn_congr_of_onlyQ {P : Query → Prop} {α : Type} {oa : OracleComp HashSpec α}
    (hoa : OnlyQ P oa) {h1 h2 : Hash} (heq : ∀ q, P q → h1 q = h2 q) :
    evalWithAnswerFn h1 oa = evalWithAnswerFn h2 oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change evalWithAnswerFn h1 (k (h1 q)) = evalWithAnswerFn h2 (k (h2 q))
    rw [heq q hoa.1]
    exact ih (h2 q) (hoa.2 (h2 q))

theorem queryTrace_congr_of_onlyQ {P : Query → Prop} {α : Type} {oa : OracleComp HashSpec α}
    (hoa : OnlyQ P oa) {h1 h2 : Hash} (heq : ∀ q, P q → h1 q = h2 q) :
    queryTrace h1 oa = queryTrace h2 oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change q :: queryTrace h1 (k (h1 q)) = q :: queryTrace h2 (k (h2 q))
    rw [heq q hoa.1, ih (h2 q) (hoa.2 (h2 q))]

theorem calls_congr_of_onlyQ {P : Query → Prop} {α : Type} {oa : OracleComp HashSpec α}
    (hoa : OnlyQ P oa) {h1 h2 : Hash} (heq : ∀ q, P q → h1 q = h2 q) : calls h1 oa = calls h2 oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change 1 + calls h1 (k (h1 q)) = 1 + calls h2 (k (h2 q))
    rw [heq q hoa.1, ih (h2 q) (hoa.2 (h2 q))]

attribute [local irreducible] OnlyQ

theorem noHdr_pure {α : Type} (a : α) : NoHdr (pure a : OracleComp HashSpec α) := onlyQ_pure _ a

theorem noHdr_hQuery {q : Query} : NoHdr (hQuery q) ↔ ¬ HandleHdr q := onlyQ_hQuery _ q

theorem noHdr_bind {α β : Type} {oa : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    (hoa : NoHdr oa) (hf : ∀ a, NoHdr (f a)) : NoHdr (oa >>= f) := onlyQ_bind hoa hf

theorem swapHash_eq_of_not_handleHdr (c : Nat) (h : Hash) (q : Query) (hq : ¬ HandleHdr q) :
    swapHash c h q = h q := by
  show h (swapQ c q) = h q
  unfold swapQ
  rw [if_neg hq]

theorem evalWithAnswerFn_swapHash_of_noHdr {α : Type} {oa : OracleComp HashSpec α} (hoa : NoHdr oa)
    (c : Nat) (h : Hash) : evalWithAnswerFn (swapHash c h) oa = evalWithAnswerFn h oa :=
  evalWithAnswerFn_congr_of_onlyQ hoa (swapHash_eq_of_not_handleHdr c h)

theorem queryTrace_swapHash_of_noHdr {α : Type} {oa : OracleComp HashSpec α} (hoa : NoHdr oa)
    (c : Nat) (h : Hash) : queryTrace (swapHash c h) oa = queryTrace h oa :=
  queryTrace_congr_of_onlyQ hoa (swapHash_eq_of_not_handleHdr c h)

theorem calls_swapHash_of_noHdr {α : Type} {oa : OracleComp HashSpec α} (hoa : NoHdr oa)
    (c : Nat) (h : Hash) : calls (swapHash c h) oa = calls h oa :=
  calls_congr_of_onlyQ hoa (swapHash_eq_of_not_handleHdr c h)

/-! #### Header arithmetic (private copies of `StaticSwap.lean` section 1) -/

private theorem packHdr0_toNat (t k l i j s m : Nat) :
    (packHdr0 t k l i j s m).toNat =
      t % 256 + k % 16 * 256 + l % 16 * 4096 + i % 4096 * 65536 + j % 32 * 268435456 +
        s % 128 * 8589934592 + m % 16777216 * 1099511627776 := by
  simp only [packHdr0, BitVec.toNat_ofNat, Nat.reducePow]
  omega

private theorem unpackWord_wireCircuit_zero (b : Nat) (hb : 1 ≤ b) (kind layer w1 i1 i2 st : Nat)
    (ns : List Node) :
    unpackWord (wireCircuit b hb kind layer w1 i1 i2 st ns).2 0 =
      packHdr0 TAG_CIRCUIT kind layer i1 i2 st (hiMaskOf ns) := by
  unfold wireCircuit
  rw [query_word b hb _ (by omega)]
  simp

set_option maxHeartbeats 1000000 in
private theorem handleHdr_wireCircuit (b : Nat) (hb : 1 ≤ b) (kind layer w1 i1 i2 st : Nat) (ns : List Node) :
    HandleHdr (wireCircuit b hb kind layer w1 i1 i2 st ns) ↔
      kind % 16 = KIND_H_HT ∧ layer % 16 = 3 ∧ i1 % 4096 = 7 ∧ i2 % 32 = 5 := by
  simp only [HandleHdr, unpackWord_wireCircuit_zero, packHdr0_toNat, TAG_CIRCUIT, KIND_H_HT,
    Nat.reducePow]
  constructor
  · intro hh; omega
  · intro hh; omega

private theorem queryTag_eq_word0 (q : Query) : queryTag q = (unpackWord q.2 0).toNat % 256 := by
  simp only [queryTag, unpackWord, BitVec.extractLsb'_toNat, Nat.mul_zero, Nat.shiftRight_zero,
    Nat.reducePow]
  omega

private theorem not_handleHdr_of_queryTag {q : Query} (hq : queryTag q ≠ TAG_CIRCUIT) : ¬ HandleHdr q := by
  intro hH
  apply hq
  rw [queryTag_eq_word0]
  simp only [HandleHdr] at hH
  exact hH.1

private theorem not_handleHdr_wireHMsg (r : RVal) (m : Message) : ¬ HandleHdr (wireHMsg r m) :=
  not_handleHdr_of_queryTag (by rw [queryTag_wireHMsg]; decide)

private theorem not_handleHdr_wireHWots (l t lf c : Nat) (a b : Node) : ¬ HandleHdr (wireHWots l t lf c a b) :=
  not_handleHdr_of_queryTag (by rw [queryTag_wireHWots]; decide)

private theorem not_handleHdr_wireF (l t lf ch st : Nat) (nd : Node) : ¬ HandleHdr (wireF l t lf ch st nd) := by
  unfold wireF; rw [handleHdr_wireCircuit]; simp [KIND_F_HT, KIND_H_HT]

private theorem not_handleHdr_wireWotsLeaf (l t lf : Nat) (es : List Node) :
    ¬ HandleHdr (wireWotsLeaf l t lf es) := by
  unfold wireWotsLeaf; rw [handleHdr_wireCircuit]; simp [KIND_WOTS_LEAF, KIND_H_HT]

private theorem not_handleHdr_wireBgsGuard (pos bkt l own d idx st : Nat) (nd : Node) :
    ¬ HandleHdr (wireBgsGuard pos bkt l own d idx st nd) := by
  unfold wireBgsGuard; rw [handleHdr_wireCircuit]; simp [KIND_BGS_GUARD, KIND_H_HT]

private theorem not_handleHdr_wireBgsLeaf (pos bkt l own lf : Nat) (g : Node) (nr : Option Node) :
    ¬ HandleHdr (wireBgsLeaf pos bkt l own lf g nr) := by
  unfold wireBgsLeaf; rw [handleHdr_wireCircuit]; simp [KIND_BGS_LEAF, KIND_H_HT]

private theorem not_handleHdr_wireBgsNode (pos bkt l own d idx : Nat) (a b : Node) :
    ¬ HandleHdr (wireBgsNode pos bkt l own d idx a b) := by
  unfold wireBgsNode; rw [handleHdr_wireCircuit]; simp [KIND_BGS_NODE, KIND_H_HT]

private theorem not_handleHdr_wireBgsMerkle (pos bkt ht idx : Nat) (a b : Node) :
    ¬ HandleHdr (wireBgsMerkle pos bkt ht idx a b) := by
  unfold wireBgsMerkle; rw [handleHdr_wireCircuit]; simp [KIND_BGS_MERKLE, KIND_H_HT]

private theorem not_handleHdr_wireH {l t i ht : Nat} {a b : Node}
    (hne : ¬ (l % 16 = 3 ∧ i % 4096 = 7 ∧ ht % 32 = 5)) : ¬ HandleHdr (wireH l t i ht a b) := by
  intro hh
  apply hne
  unfold wireH at hh
  rw [handleHdr_wireCircuit] at hh
  exact hh.2

/-! #### The verifier's sub-programs -/

theorem noHdr_bgsGuardChainM (pos layer owner depth nodeIdx : Nat) :
    ∀ steps start nd, NoHdr (bgsGuardChainM pos layer owner depth nodeIdx start steps nd) := by
  intro steps
  induction steps with
  | zero => intro start nd; simp only [bgsGuardChainM]; exact noHdr_pure _
  | succ steps ih =>
    intro start nd
    simp only [bgsGuardChainM]
    exact noHdr_bind (noHdr_hQuery.2 (not_handleHdr_wireBgsGuard _ _ _ _ _ _ _ _)) fun _ => ih _ _

theorem noHdr_bgsVerifyOwnerClimbM (pos layer owner : Nat) (cw : BgsDigits) (sigLayer : List Node) :
    ∀ rem h0 idx st, NoHdr (bgsVerifyOwnerClimbM pos layer owner cw sigLayer rem h0 idx st) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp only [bgsVerifyOwnerClimbM]; exact noHdr_pure _
  | succ rem ih =>
    intro h0 idx st
    simp only [bgsVerifyOwnerClimbM]
    refine noHdr_bind (noHdr_bgsGuardChainM _ _ _ _ _ _ _ _) fun gCur => ?_
    refine noHdr_bind (noHdr_bgsGuardChainM _ _ _ _ _ _ _ _) fun gSib => ?_
    exact noHdr_bind (noHdr_hQuery.2 (not_handleHdr_wireBgsNode _ _ _ _ _ _ _ _)) fun _ => ih _ _ _

theorem noHdr_bgsVerifyLayerM (pos layer owner leaf : Nat) (cw : BgsDigits)
    (childRoot : Option (BitVec 256)) (sigLayer : List Node) :
    NoHdr (bgsVerifyLayerM pos layer owner leaf cw childRoot sigLayer) := by
  simp only [bgsVerifyLayerM, bgsVerifyLeafNodeM, bind_assoc]
  refine noHdr_bind (noHdr_bgsGuardChainM _ _ _ _ _ _ _ _) fun gEnd => ?_
  refine noHdr_bind (noHdr_hQuery.2 (not_handleHdr_wireBgsLeaf _ _ _ _ _ _ _)) fun a => ?_
  refine noHdr_bind (noHdr_pure _) fun leafNd => ?_
  exact noHdr_bind (noHdr_bgsVerifyOwnerClimbM _ _ _ _ _ _ _ _ _) fun _ => noHdr_pure _

theorem noHdr_bgsVerifyLayersM (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node) :
    ∀ rem childRoot, NoHdr (bgsVerifyLayersM gd nodes rem childRoot) := by
  intro rem
  induction rem with
  | zero => intro _; simp only [bgsVerifyLayersM]; exact noHdr_pure _
  | succ rem ih =>
    intro childRoot
    simp only [bgsVerifyLayersM]
    exact noHdr_bind (noHdr_bgsVerifyLayerM _ _ _ _ _ _ _) fun _ => ih _

theorem noHdr_bgsVerifyMerkleM (pos : Nat) :
    ∀ (auth : List Node) (ht idx : Nat) (cur : BitVec 256), NoHdr (bgsVerifyMerkleM pos ht idx auth cur) := by
  intro auth
  induction auth with
  | nil => intro _ _ _; simp only [bgsVerifyMerkleM]; exact noHdr_pure _
  | cons sib rest ih =>
    intro ht idx cur
    simp only [bgsVerifyMerkleM]
    exact noHdr_bind (noHdr_hQuery.2 (not_handleHdr_wireBgsMerkle _ _ _ _ _ _)) fun _ => ih _ _ _

theorem noHdr_bgsVerifyFtsM (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node) :
    NoHdr (bgsVerifyFtsM gd nodes) := by
  have h1 := noHdr_bgsVerifyLayersM gd nodes BGS_R none
  have h2 : ∀ r : BitVec 256, NoHdr (bgsVerifyMerkleM gd.pos.toNat 0 gd.uIdx.val
      ((sliceNodes nodes BGS_OTREE_SIG_BASE BGS_U).take (BGS_U - 1)) r >>= fun top =>
        pure (mergedChildren (gd.uIdx.val / 2 ^ (BGS_U - 1)) top
          ((sliceNodes nodes BGS_OTREE_SIG_BASE BGS_U).getD (BGS_U - 1) 0))) :=
    fun r => noHdr_bind (noHdr_bgsVerifyMerkleM _ _ _ _ _) fun _ => noHdr_pure _
  unfold bgsVerifyFtsM
  exact noHdr_bind h1 h2

theorem noHdr_chainM (layer tree leaf chain : Nat) :
    ∀ steps start nd, NoHdr (chainM layer tree leaf chain start steps nd) := by
  intro steps
  induction steps with
  | zero => intro start nd; simp only [chainM]; exact noHdr_pure _
  | succ steps ih =>
    intro start nd
    simp only [chainM]
    exact noHdr_bind (noHdr_hQuery.2 (not_handleHdr_wireF _ _ _ _ _ _)) fun _ => ih _ _

theorem noHdr_verifyLeafM (layer tree leaf : Nat) (vf : Nat → Nat) (chains : List Node) :
    NoHdr (verifyLeafM layer tree leaf vf chains) := by
  unfold verifyLeafM
  have hgo : ∀ (cs : List Node) (ci : Nat) (acc : List Node),
      NoHdr (verifyLeafM.goChains layer tree leaf vf (htW layer - 1) ci cs acc) := by
    intro cs
    induction cs with
    | nil => intro _ _; simp only [verifyLeafM.goChains]; exact noHdr_pure _
    | cons c rest ih =>
      intro ci acc
      simp only [verifyLeafM.goChains]
      exact noHdr_bind (noHdr_chainM _ _ _ _ _ _ _) fun _ => ih _ _
  exact noHdr_bind (hgo chains 0 []) fun _ => noHdr_hQuery.2 (not_handleHdr_wireWotsLeaf _ _ _ _)

/-- A climb at layer `3` from height `lvl` with index `idx`: if it starts at or below height `5` with
    `idx * 2 ^ lvl < 448` (the leaf is below `416`), and does not reach height `37`, it never asks node index
    `7` at height field `5`. Other layers have another layer field. -/
theorem noHdr_authClimbM (layer tree : Nat) :
    ∀ (auth : List Node) (lvl idx : Nat) (cur : BitVec 256),
      (layer % 16 = 3 → (lvl ≤ 5 → idx * 2 ^ lvl < 448) ∧ lvl + auth.length ≤ 37) →
        NoHdr (authClimbM layer tree lvl idx auth cur) := by
  intro auth
  induction auth with
  | nil => intro _ _ _ _; simp only [authClimbM]; exact noHdr_pure _
  | cons sib rest ih =>
    intro lvl idx cur hinv
    simp only [authClimbM]
    apply noHdr_bind
    · rw [noHdr_hQuery]
      apply not_handleHdr_wireH
      rintro ⟨h3, h7, h5⟩
      obtain ⟨hA, hB⟩ := hinv h3
      simp only [List.length_cons] at hB
      by_cases hl5 : lvl ≤ 5
      · have hlv : lvl = 5 := by omega
        subst hlv
        have h1 := hA le_rfl
        have h32 : (2 : Nat) ^ 5 = 32 := by norm_num
        rw [h32] at h1
        omega
      · omega
    · intro ans
      apply ih
      intro h3
      obtain ⟨hA, hB⟩ := hinv h3
      simp only [List.length_cons] at hB
      refine ⟨fun hl => ?_, by omega⟩
      have h1 := hA (by omega)
      have h2 : idx / 2 * 2 ^ (lvl + 1) ≤ idx * 2 ^ lvl :=
        calc idx / 2 * 2 ^ (lvl + 1) = (idx / 2 * 2) * 2 ^ lvl := by rw [pow_succ]; ring
          _ ≤ idx * 2 ^ lvl := Nat.mul_le_mul_right _ (Nat.div_mul_le_self idx 2)
      exact lt_of_le_of_lt h2 h1

/-- Position bits below the top layer still to be consumed by the loop with `rem` layers left. -/
def posBits : Nat → Nat
  | 4 => 28
  | 3 => 19
  | 2 => 10
  | _ => 0

theorem noHdr_verifyHtPreA (ctrs : Fin D_LAYERS → Nat) (authF : Nat → List Node) (s1F : Nat → Node)
    (othF : Nat → List Node) :
    ∀ rem remPos cur, rem ≤ D_LAYERS → remPos < 416 * 2 ^ posBits rem →
      NoHdr (verifyHtPreA ctrs authF s1F othF rem remPos cur) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _; simp only [verifyHtPreA]; exact noHdr_pure _
  | succ rem ih =>
    intro remPos cur hrem hpos
    have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 := by unfold D_LAYERS at hrem; omega
    simp only [verifyHtPreA]
    refine noHdr_bind (noHdr_hQuery.2 (not_handleHdr_wireHWots _ _ _ _ _ _)) fun wAns => ?_
    split
    · exact noHdr_pure _
    · split
      · exact noHdr_pure _
      · refine noHdr_bind (noHdr_verifyLeafM _ _ _ _ _) fun leafAns => ?_
        split
        · rename_i hm
          refine noHdr_bind (noHdr_authClimbM _ _ _ _ _ _ fun h3 => ?_) fun top => ?_
          · exfalso
            unfold htMerged at hm
            have := of_decide_eq_true hm
            omega
          · apply ih _ _ (by omega)
            rcases hcases with rfl | rfl | rfl | rfl
            · exfalso; revert hm; decide
            · simp only [posBits, D_LAYERS, htHeight, Nat.reduceAdd, Nat.reduceSub] at hpos ⊢
              omega
            · simp only [posBits, D_LAYERS, htHeight, Nat.reduceAdd, Nat.reduceSub] at hpos ⊢
              omega
            · simp only [posBits, D_LAYERS, htHeight, Nat.reduceAdd, Nat.reduceSub] at hpos ⊢
              omega
        · rename_i hm
          refine noHdr_bind (noHdr_authClimbM _ _ _ _ _ _ fun h3 => ⟨fun _ => ?_, ?_⟩) fun _ =>
            noHdr_pure _
          · have hr0 : rem = 0 := by
              unfold htMerged D_LAYERS at hm; simp at hm; unfold D_LAYERS at hrem; omega
            subst hr0
            simp only [posBits, D_LAYERS, htHeight, Nat.reduceAdd, Nat.reduceSub, pow_zero, mul_one] at hpos ⊢
            omega
          · rw [List.length_take]
            have : htHeight (D_LAYERS - (rem + 1)) ≤ 10 := by unfold htHeight; split <;> omega
            omega

theorem noHdr_verifyHtPre (p : ParsedSig) (gd : GoodDigest) (cur : Node × Node) :
    NoHdr (verifyHtPre p D_LAYERS gd.pos.toNat cur) := by
  apply noHdr_verifyHtPreA _ _ _ _ _ _ _ le_rfl
  have h := goodDigest_leaf3_lt gd
  have h416 : htN 3 = 416 := rfl
  rw [h416, Nat.div_lt_iff_lt_mul (by positivity)] at h
  exact h

theorem noHdr_finishTop (sib : Node) (t : TopCtx) : NoHdr (finishTop sib t) := by
  unfold finishTop
  apply noHdr_authClimbM
  intro _
  refine ⟨fun h => absurd h (by decide), ?_⟩
  rw [List.length_singleton]
  decide

theorem noHdr_finishOpt (sibF : TopCtx → Node) (r : Option TopCtx) : NoHdr (finishOpt sibF r) := by
  rcases r with _ | t
  · exact noHdr_pure _
  · exact noHdr_bind (noHdr_finishTop _ _) fun _ => noHdr_pure _

theorem noHdr_tailWith (pk : PublicKey) (sibF : Node → TopCtx → Node) (r : Option (Node × TopCtx)) :
    NoHdr (tailWith pk sibF r) := by
  rcases r with _ | ⟨a38, t⟩
  · exact noHdr_pure _
  · refine noHdr_bind (noHdr_finishTop _ _) fun top => ?_
    split_ifs <;> exact noHdr_pure _

theorem noHdr_completeCore (m : Message) (s : Bytes S7_BYTES) : NoHdr (completeCore m s) := by
  unfold completeCore
  split
  · exact noHdr_pure _
  · refine noHdr_bind (noHdr_hQuery.2 (not_handleHdr_wireHMsg _ _)) fun hAns => ?_
    split
    · exact noHdr_pure _
    · split
      · exact noHdr_pure _
      · refine noHdr_bind (noHdr_bgsVerifyFtsM _ _) fun children => ?_
        exact noHdr_bind (noHdr_verifyHtPre _ _ _) fun _ => noHdr_pure _

theorem noHdr_completeM (m : Message) (s : Bytes S7_BYTES) : NoHdr (completeM m s) :=
  noHdr_bind (noHdr_completeCore m s) fun _ => noHdr_pure _

theorem noHdr_verifyIdeal7 (x : Message × PublicKey × Bytes S7_BYTES) : NoHdr (verifyIdeal7 x) := by
  rcases x with ⟨m, pk, s⟩
  rw [verifyIdeal7_eq_core]
  exact noHdr_bind (noHdr_completeCore m s) fun r => noHdr_tailWith _ _ r

/-- The parent's verifier, on every input. -/
theorem noHdr_verifyIdeal (x : Message × PublicKey × Bytes S_BYTES) : NoHdr (verifyIdeal x) := by
  rcases x with ⟨m, pk, sig⟩
  unfold verifyIdeal
  dsimp only
  split
  · exact noHdr_pure _
  · refine noHdr_bind (noHdr_hQuery.2 (not_handleHdr_wireHMsg _ _)) fun hAns => ?_
    split
    · exact noHdr_pure _
    · split
      · exact noHdr_pure _
      · refine noHdr_bind (noHdr_bgsVerifyFtsM _ _) fun children => ?_
        refine noHdr_bind ?_ fun topRes => ?_
        · rw [verifyHtLoop_eq_pre _ _ _ _ le_rfl]
          exact noHdr_bind (noHdr_verifyHtPre _ _ _) fun r => noHdr_finishOpt _ r
        · split
          · exact noHdr_pure _
          · split_ifs <;> exact noHdr_pure _

/-- Swap invariance of the parent's verifier. -/
theorem evalWithAnswerFn_swapHash_verifyIdeal (c : Nat) (h : Hash) (x : Message × PublicKey × Bytes S_BYTES) :
    evalWithAnswerFn (swapHash c h) (verifyIdeal x) = evalWithAnswerFn h (verifyIdeal x) :=
  evalWithAnswerFn_swapHash_of_noHdr (noHdr_verifyIdeal x) c h

/-- Swap invariance of Tail7's verifier. -/
theorem evalWithAnswerFn_swapHash_verifyIdeal7 (c : Nat) (h : Hash) (x : Message × PublicKey × Bytes S7_BYTES) :
    evalWithAnswerFn (swapHash c h) (verifyIdeal7 x) = evalWithAnswerFn h (verifyIdeal7 x) :=
  evalWithAnswerFn_swapHash_of_noHdr (noHdr_verifyIdeal7 x) c h

/-- Swap invariance of the completion. -/
theorem evalWithAnswerFn_swapHash_completeM (c : Nat) (h : Hash) (m : Message) (s : Bytes S7_BYTES) :
    evalWithAnswerFn (swapHash c h) (completeM m s) = evalWithAnswerFn h (completeM m s) :=
  evalWithAnswerFn_swapHash_of_noHdr (noHdr_completeM m s) c h

theorem complete7_swapHash (c : Nat) (h : Hash) (m : Message) (s : Bytes S7_BYTES) :
    complete7 (swapHash c h) m s = complete7 h m s :=
  evalWithAnswerFn_swapHash_completeM c h m s

theorem queryTrace_swapHash_verifyIdeal (c : Nat) (h : Hash) (x : Message × PublicKey × Bytes S_BYTES) :
    queryTrace (swapHash c h) (verifyIdeal x) = queryTrace h (verifyIdeal x) :=
  queryTrace_swapHash_of_noHdr (noHdr_verifyIdeal x) c h

theorem calls_swapHash_verifyIdeal (c : Nat) (h : Hash) (x : Message × PublicKey × Bytes S_BYTES) :
    calls (swapHash c h) (verifyIdeal x) = calls h (verifyIdeal x) :=
  calls_swapHash_of_noHdr (noHdr_verifyIdeal x) c h

theorem calls_swapHash_completeM (c : Nat) (h : Hash) (m : Message) (s : Bytes S7_BYTES) :
    calls (swapHash c h) (completeM m s) = calls h (completeM m s) :=
  calls_swapHash_of_noHdr (noHdr_completeM m s) c h

theorem queryTrace_swapHash_verifyIdeal7 (c : Nat) (h : Hash) (x : Message × PublicKey × Bytes S7_BYTES) :
    queryTrace (swapHash c h) (verifyIdeal7 x) = queryTrace h (verifyIdeal7 x) :=
  queryTrace_swapHash_of_noHdr (noHdr_verifyIdeal7 x) c h

theorem calls_swapHash_verifyIdeal7 (c : Nat) (h : Hash) (x : Message × PublicKey × Bytes S7_BYTES) :
    calls (swapHash c h) (verifyIdeal7 x) = calls h (verifyIdeal7 x) :=
  calls_swapHash_of_noHdr (noHdr_verifyIdeal7 x) c h

/-! ### Axioms -/

#print axioms decodeSig_fill7
#print axioms verifyIdeal7_eq_core
#print axioms verifyIdeal_fill7_eq_core
#print axioms dropByte_complete7
#print axioms getLsbD_complete7_pad
#print axioms evalWithAnswerFn_verifyIdeal7_complete
#print axioms queryTrace_verifyIdeal7_complete
#print axioms calls_verifyIdeal7_complete
#print axioms compBlocks_verifyIdeal7_complete
#print axioms calls_completeM_le
#print axioms compBlocks_completeM_le
#print axioms complete7_ne_of_ne
#print axioms evalWithAnswerFn_swapHash_verifyIdeal
#print axioms evalWithAnswerFn_swapHash_verifyIdeal7
#print axioms evalWithAnswerFn_swapHash_completeM
#print axioms complete7_swapHash
#print axioms noHdr_verifyIdeal
#print axioms queryTrace_swapHash_verifyIdeal7
#print axioms calls_swapHash_verifyIdeal7

end ShrincsGolfCandidate.Tail7.Security
