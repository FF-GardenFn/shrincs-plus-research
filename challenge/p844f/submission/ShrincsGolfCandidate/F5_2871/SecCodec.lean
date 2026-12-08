import ShrincsGolfCandidate.F5_2871.Spec

/-!
# F5_2871 Query & Node Injectivity Codecs for Security and Extraction

Provides lossless word-extraction and injectivity lemmas for every `F5_2871` oracle query
(1-block `qBlock1` and 8B-header 6-block `qBlock6` for `WOTS_COMPRESS`, `l ≤ 23`),
plus `NodeC`/`NodeM` codecs and Merkle sibling arithmetic.
-/

namespace ShrincsGolfCandidate.F5_2871.SecCodec

open ShrincsGolf
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Spec

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-- Recover any 64-bit word `j` of a query. -/
def queryWord (q : Query) (j : Nat) : BitVec 64 :=
  q.2.extractLsb' (64 * j) 64

/-- Recover any 64-bit word of a one-block request. -/
def firstBlockWord (q : Query) (j : Fin 8) : BitVec 64 :=
  q.2.extractLsb' (64 * j.val) 64

theorem firstBlockWord_qBlock1 (a b c d e f g h : BitVec 64) (j : Fin 8) :
    firstBlockWord (qBlock1 a b c d e f g h) j = ![a, b, c, d, e, f, g, h] j := by
  exact unpackWord_packWords _ j

theorem qBlock1_words {a b c d e f g h a' b' c' d' e' f' g' h' : BitVec 64}
    (eq : qBlock1 a b c d e f g h = qBlock1 a' b' c' d' e' f' g' h') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' ∧ g = g' ∧ h = h' := by
  have atWord (j : Fin 8) := congrArg (fun q => firstBlockWord q j) eq
  simp only [firstBlockWord_qBlock1] at atWord
  exact ⟨atWord 0, atWord 1, atWord 2, atWord 3, atWord 4, atWord 5, atWord 6, atWord 7⟩

def queryNode (q : Query) (j : Nat) : Node :=
  (q.2.extractLsb' (64 * j) 64, q.2.extractLsb' (64 * (j + 1)) 64)

theorem queryNode_qBlock1_2 (a b : BitVec 64) (x y z : Node) :
    queryNode (qBlock1 a b x.1 x.2 y.1 y.2 z.1 z.2) 2 = x := by
  change (firstBlockWord _ 2, firstBlockWord _ 3) = x
  rw [firstBlockWord_qBlock1, firstBlockWord_qBlock1]
  rfl

theorem message_eq_of_words {m n : Message}
    (h₀ : m.extractLsb' 0 64 = n.extractLsb' 0 64)
    (h₁ : m.extractLsb' 64 64 = n.extractLsb' 64 64)
    (h₂ : m.extractLsb' 128 64 = n.extractLsb' 128 64)
    (h₃ : m.extractLsb' 192 64 = n.extractLsb' 192 64) : m = n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases a : i < 64
  · have h := congrArg (fun w : BitVec 64 => w.getLsbD i) h₀
    simpa [BitVec.getLsbD_extractLsb', a] using h
  · by_cases b : i < 128
    · have h := congrArg (fun w : BitVec 64 => w.getLsbD (i - 64)) h₁
      simpa only [BitVec.getLsbD_extractLsb', show i - 64 < 64 by omega, decide_true,
        Bool.true_and, show 64 + (i - 64) = i by omega] using h
    · by_cases c : i < 192
      · have h := congrArg (fun w : BitVec 64 => w.getLsbD (i - 128)) h₂
        simpa only [BitVec.getLsbD_extractLsb', show i - 128 < 64 by omega, decide_true,
          Bool.true_and, show 128 + (i - 128) = i by omega] using h
      · have h := congrArg (fun w : BitVec 64 => w.getLsbD (i - 192)) h₃
        simpa only [BitVec.getLsbD_extractLsb', show i - 192 < 64 by omega, decide_true,
          Bool.true_and, show 192 + (i - 192) = i by omega] using h

/-- `reqHMsgFolded` is completely injective on `(salt, msg)`. -/
theorem hMsg_input_injective {s s' : Salt} {m m' : Message}
    (h : reqHMsgFolded s m = reqHMsgFolded s' m') :
    s = s' ∧ m = m' := by
  have hw := qBlock1_words h
  have hmsg : m = m' := message_eq_of_words hw.2.2.2.2.1 hw.2.2.2.2.2.1 hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2
  exact ⟨salt_eq_of_parts hw.2.2.1 hw.2.2.2.1, hmsg⟩

/-- Extract the 97-bit salt from `reqHMsgFolded` (words `2` and `3`). -/
def hMsgSaltOf (q : Query) : Salt :=
  mkSalt (queryWord q 2) (queryWord q 3)

theorem hMsgSaltOf_reqHMsgFolded (s : Salt) (m : Message) :
    hMsgSaltOf (reqHMsgFolded s m) = s := by
  have h2 : queryWord (reqHMsgFolded s m) 2 = saltLo s :=
    firstBlockWord_qBlock1 _ _ _ _ _ _ _ _ 2
  have h3 : queryWord (reqHMsgFolded s m) 3 = saltHi s :=
    firstBlockWord_qBlock1 _ _ _ _ _ _ _ _ 3
  unfold hMsgSaltOf
  rw [h2, h3, mkSalt_parts]

/-! ### 8B-header 6-block `qBlock6` (`WOTS_COMPRESS`, `l ≤ 23`) injectivity -/

theorem qBlock6_slot (l : Nat) (hl : l ≤ 23) (w0 : BitVec 64)
    (ends : Fin l → NodeC) (c : Fin l) :
    queryNode (qBlock6 l hl w0 ends) (1 + 2 * c.val) = wotsSlotWords (ends c) := by
  let words (i : Fin 48) : BitVec 64 :=
    if _h0 : i.val = 0 then w0
    else if h : i.val < 1 + 2 * l then
      let k : Fin l := ⟨(i.val - 1) / 2, by omega⟩
      let sw := wotsSlotWords (ends k)
      if (i.val - 1) % 2 = 0 then sw.1 else sw.2
    else if i.val = 47 then wotsOverflowMask ends
    else 0#64
  change (unpackWord (packWords 48 words) ⟨1 + 2 * c.val, by omega⟩,
    unpackWord (packWords 48 words) ⟨1 + 2 * c.val + 1, by omega⟩) = wotsSlotWords (ends c)
  have idx : (⟨1 + 2 * c.val + 1, by omega⟩ : Fin 48) = ⟨2 + 2 * c.val, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [idx, unpackWord_packWords, unpackWord_packWords]
  have ha : 1 + 2 * c.val < 1 + 2 * l := by omega
  have hb : 2 + 2 * c.val < 1 + 2 * l := by omega
  have ca : (⟨(1 + 2 * c.val - 1) / 2, by omega⟩ : Fin l) = c := Fin.ext (by dsimp only; omega)
  have cb : (⟨(2 + 2 * c.val - 1) / 2, by omega⟩ : Fin l) = c := Fin.ext (by dsimp only; omega)
  simp only [words, show 1 + 2 * c.val ≠ 0 by omega, show 2 + 2 * c.val ≠ 0 by omega,
    ha, hb, ↓reduceDIte, show (1 + 2 * c.val - 1) % 2 = 0 by omega,
    show (2 + 2 * c.val - 1) % 2 ≠ 0 by omega, ↓reduceIte, ca, cb]

theorem qBlock6_overflow (l : Nat) (hl : l ≤ 23) (w0 : BitVec 64) (ends : Fin l → NodeC) :
    queryWord (qBlock6 l hl w0 ends) 47 = wotsOverflowMask ends := by
  unfold queryWord qBlock6
  change unpackWord _ (47 : Fin 48) = _
  rw [unpackWord_packWords]
  have hbound : ¬ 47 < 1 + 2 * l := by omega
  simp [hbound]

theorem qBlock6_payload_injective (l : Nat) (hl : l ≤ 23) (w0 : BitVec 64) :
    Function.Injective (qBlock6 l hl w0) := by
  intro xs ys he
  funext c
  have hslot := congrArg (fun q => queryNode q (1 + 2 * c.val)) he
  simp only [qBlock6_slot] at hslot
  have hmask := congrArg (fun q => queryWord q 47) he
  simp only [qBlock6_overflow] at hmask
  have hbit : (xs c).2.2.val / 32 = (ys c).2.2.val / 32 := by
    rw [← wotsOverflowMask_bit hl xs c, ← wotsOverflowMask_bit hl ys c, hmask]
  exact wotsSlotWords_and_overflow_injective hslot hbit

theorem wotsCompress_payload_injective (l : Nat) (hl : l ≤ 23) (layer lf : Nat)
    (htTree : BitVec 64) :
    Function.Injective (reqWotsCompress l hl layer lf htTree) :=
  qBlock6_payload_injective l hl (w0WotsCompress layer lf htTree)

/-! ### Payload injectivity for 1-block `tag = 0` queries -/

theorem reqBgsGuard_node_injective (ri ow lf st : Nat) (ta : BitVec 64) :
    Function.Injective (reqBgsGuard ri ow lf st ta) := by
  intro a b h
  have hw := qBlock1_words h
  exact nodeCTo128_quint_injective (Prod.ext hw.2.2.1 hw.2.2.2.1) hw.2.2.2.2.2.2.1

theorem reqBgsLeaf_payload_injective (ri ow lf : Nat) (ta : BitVec 64)
    {g g' c c' : NodeC} (h : reqBgsLeaf ri ow lf ta g c = reqBgsLeaf ri ow lf ta g' c') :
    g = g' ∧ c = c' := by
  have hw := qBlock1_words h
  exact ⟨nodeCTo128_quint_injective (Prod.ext hw.2.2.1 hw.2.2.2.1) hw.2.2.2.2.2.2.1,
    nodeCTo128_quint_injective (Prod.ext hw.2.2.2.2.1 hw.2.2.2.2.2.1) hw.2.2.2.2.2.2.2⟩

theorem reqBgsEdge_node_injective (ri ow d idx st : Nat) (ta : BitVec 64) :
    Function.Injective (reqBgsEdge ri ow d idx st ta) := by
  intro a b h
  have hw := qBlock1_words h
  exact nodeCTo128_quint_injective (Prod.ext hw.2.2.1 hw.2.2.2.1) hw.2.2.2.2.2.2.1

theorem reqBgsMerge_payload_injective (ri ow d p : Nat) (ta : BitVec 64)
    {l l' r r' : NodeC} (h : reqBgsMerge ri ow d p ta l r = reqBgsMerge ri ow d p ta l' r') :
    l = l' ∧ r = r' := by
  have hw := qBlock1_words h
  exact ⟨nodeCTo128_quint_injective (Prod.ext hw.2.2.1 hw.2.2.2.1) hw.2.2.2.2.2.2.1,
    nodeCTo128_quint_injective (Prod.ext hw.2.2.2.2.1 hw.2.2.2.2.2.1) hw.2.2.2.2.2.2.2⟩

theorem reqBgsTopMerge_payload_injective (lvl p : Nat) (ta : BitVec 64)
    {l l' r r' : NodeM} (h : reqBgsTopMerge lvl p ta l r = reqBgsTopMerge lvl p ta l' r') :
    l = l' ∧ r = r' := by
  have hw := qBlock1_words h
  exact ⟨packNodeM_injective (Prod.ext hw.2.2.1 hw.2.2.2.1),
    packNodeM_injective (Prod.ext hw.2.2.2.2.1 hw.2.2.2.2.2.1)⟩

theorem reqBgsTopMerge5_payload_injective (p : Nat) (ta : BitVec 64)
    {l l' r r' : NodeC} (h : reqBgsTopMerge5 p ta l r = reqBgsTopMerge5 p ta l' r') :
    l = l' ∧ r = r' := by
  have hw := qBlock1_words h
  exact ⟨nodeCTo128_quint_injective (Prod.ext hw.2.2.1 hw.2.2.2.1) hw.2.2.2.2.2.2.1,
    nodeCTo128_quint_injective (Prod.ext hw.2.2.2.2.1 hw.2.2.2.2.2.1) hw.2.2.2.2.2.2.2⟩

theorem reqWotsStep_node_injective (layer lf ch st : Nat) (ta : BitVec 64) :
    Function.Injective (reqWotsStep layer lf ch st ta) := by
  intro a b h
  have hw := qBlock1_words h
  exact nodeCTo128_quint_injective (Prod.ext hw.2.2.1 hw.2.2.2.1) hw.2.2.2.2.2.2.1

theorem reqXmssNode_payload_injective (layer ht p : Nat) (ta : BitVec 64)
    {l l' r r' : NodeM} (h : reqXmssNode layer ht p ta l r = reqXmssNode layer ht p ta l' r') :
    l = l' ∧ r = r' := by
  have hw := qBlock1_words h
  exact ⟨packNodeM_injective (Prod.ext hw.2.2.1 hw.2.2.2.1),
    packNodeM_injective (Prod.ext hw.2.2.2.2.1 hw.2.2.2.2.2.1)⟩

theorem reqWotsDigest_input_injective {ly ly' lf lf' ctr ctr' : Nat}
    (hly : ly < 16) (hly' : ly' < 16) (hlf : lf < 4096) (hlf' : lf' < 4096)
    (hctr : ctr < 2 ^ 24) (hctr' : ctr' < 2 ^ 24)
    {ta ta' : BitVec 64} {r r' : BitVec 256}
    (h : reqWotsDigest ly lf ctr ta r = reqWotsDigest ly' lf' ctr' ta' r') :
    ly = ly' ∧ lf = lf' ∧ ctr = ctr' ∧ ta = ta' ∧ r = r' := by
  have hw := qBlock1_words h
  have hr : r = r' := message_eq_of_words hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1
  have h0 := congrArg BitVec.toNat hw.1
  simp only [w0WotsDigest, BitVec.toNat_ofNat] at h0
  have hb1 : 36 + 2 ^ 8 * (ly % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (ctr % 2 ^ 24) < 2 ^ 64 := by omega
  have hb2 : 36 + 2 ^ 8 * (ly' % 16) + 2 ^ 12 * (lf' % 4096) + 2 ^ 24 * (ctr' % 2 ^ 24) < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2,
    Nat.mod_eq_of_lt hly, Nat.mod_eq_of_lt hly',
    Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hlf',
    Nat.mod_eq_of_lt hctr, Nat.mod_eq_of_lt hctr'] at h0
  refine ⟨by omega, by omega, by omega, hw.2.1, hr⟩

/-! ### `Node`, `NodeC`, `NodeM` codecs and Merkle sibling indices -/

abbrev encodeNode : Node → BitVec 128 := packNode16
abbrev decodeNode : BitVec 128 → Node := unpackNode16

/-- Canonical integer encoding of `NodeC` (`< 35 * 2^123`). -/
def encodeNodeCNat (x : NodeC) : Nat :=
  x.1.toNat + 2 ^ 64 * (x.2.1.toNat + 2 ^ 59 * x.2.2.val)

theorem encodeNodeCNat_lt (x : NodeC) : encodeNodeCNat x < 35 * 2 ^ 123 := by
  unfold encodeNodeCNat
  have h1 := x.1.isLt; have h2 := x.2.1.isLt; have h3 := x.2.2.isLt
  omega

theorem encodeNodeCNat_injective : Function.Injective encodeNodeCNat := by
  rintro ⟨a0, a1, aq⟩ ⟨b0, b1, bq⟩ h
  unfold encodeNodeCNat at h
  have ha0 := a0.isLt; have hb0 := b0.isLt
  have ha1 := a1.isLt; have hb1 := b1.isLt
  have haq := aq.isLt; have hbq := bq.isLt
  exact Prod.ext (BitVec.eq_of_toNat_eq (by omega))
    (Prod.ext (BitVec.eq_of_toNat_eq (by omega)) (Fin.ext (by omega)))

/-- Canonical integer encoding of `NodeM` (`< 35 * 2^122`). -/
def encodeNodeMNat (x : NodeM) : Nat :=
  x.1.toNat + 2 ^ 64 * (x.2.1.toNat + 2 ^ 58 * x.2.2.val)

theorem encodeNodeMNat_lt (x : NodeM) : encodeNodeMNat x < 35 * 2 ^ 122 := by
  unfold encodeNodeMNat
  have h1 := x.1.isLt; have h2 := x.2.1.isLt; have h3 := x.2.2.isLt
  omega

theorem encodeNodeMNat_injective : Function.Injective encodeNodeMNat := by
  rintro ⟨a0, a1, aq⟩ ⟨b0, b1, bq⟩ h
  unfold encodeNodeMNat at h
  have ha0 := a0.isLt; have hb0 := b0.isLt
  have ha1 := a1.isLt; have hb1 := b1.isLt
  have haq := aq.isLt; have hbq := bq.isLt
  exact Prod.ext (BitVec.eq_of_toNat_eq (by omega))
    (Prod.ext (BitVec.eq_of_toNat_eq (by omega)) (Fin.ext (by omega)))

theorem sibling_even {n : Nat} (h : n % 2 = 0) : n ^^^ 1 = n + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero]
    have hn : (n + 1) % 2 = 1 := by omega
    simp [h, hn]
  | succ i =>
    have h1 : (1 : Nat).testBit (i + 1) = false := by rw [Nat.testBit_succ]; simp
    have hn : (n + 1) / 2 = n / 2 := by omega
    rw [h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ, hn]

theorem sibling_odd {n : Nat} (h : n % 2 = 1) : n ^^^ 1 = n - 1 := by
  have he : (n - 1) % 2 = 0 := by omega
  have hx := sibling_even he
  have hn : n - 1 + 1 = n := by omega
  rw [hn] at hx
  calc
    n ^^^ 1 = ((n - 1) ^^^ 1) ^^^ 1 := by rw [hx]
    _ = n - 1 := by rw [Nat.xor_assoc]; simp

theorem child_indices (i : Nat) :
    (if i % 2 = 0 then i else i ^^^ 1) = 2 * (i / 2) ∧
    (if i % 2 = 0 then i ^^^ 1 else i) = 2 * (i / 2) + 1 := by
  by_cases h : i % 2 = 0
  · simp only [h, if_true, sibling_even h]; omega
  · simp only [h, if_false, sibling_odd (by omega : i % 2 = 1)]; omega

end ShrincsGolfCandidate.F5_2871.SecCodec
