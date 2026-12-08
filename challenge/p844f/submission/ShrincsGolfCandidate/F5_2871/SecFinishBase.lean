import ShrincsGolfCandidate.F5_2871.Security
import ShrincsGolfCandidate.F5_2871.SecPlantedTransfer

/-!
# F5_2871 Security Reduction Base (`decode`, Planting, Ideal Game, Tape Coverage, Terminal Clear)

Parameterizes the reduction over `(layout : Layout) (image : Program → Riscv.Image)` via
`f5Sub layout image` (`Sizes = { signature := SIG_BYTES }`), independent of RV64IM `Images.lean`.
-/

namespace ShrincsGolfCandidate.F5_2871.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec Wire SecCodec BgsCode Digits
open SecAdvance (Row Active digestQuery install_cache programmedAnswer)
open SecPlantedTransfer Extraction BgsCover
open SecBlindGame (Address Frame address guardAt ownerAt edgeAt topAt chainAt xmssAt queryTree)
open SecPlanting (Circuit Words structuredQueries)
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512
set_option linter.constructorNameAsVariable false

-- gate target of the signer's walk (fixed by the key and the tree answers)
variable {tgt : Nat → Nat}

abbrev F5Sizes : Sizes := { signature := SIG_BYTES }

/-- Transfer a budgeted bound for the ideal programs to the submitted images. -/
theorem f5_security_of_ideal_bound (layout : Layout) (image : Program → Riscv.Image)
    (href : F5OutputRefines layout image) (hcalls : Security.F5CallsLowerBound layout image)
    (bound : ∀ (a : Adversary F5Sizes) (Q : Nat), Spec.KEYGEN_CALLS ≤ Q →
      ∃ extra : Finset Query,
        Pr[fun r => r.1 = true ∧ r.2 ≤ Q |
          SecTransfer.idealExperiment (f5Sub layout image) Security.entries a extra] ≤
        (Q : ENNReal) / 2 ^ SECURITY_BITS) :
    (f5Sub layout image).Security := by
  intro a Q _
  change Pr[fun r => r.1 = true ∧ r.2 ≤ Q | (f5Sub layout image).securityExperiment a] ≤ _
  by_cases enough : Spec.KEYGEN_CALLS ≤ Q
  · obtain ⟨extra, h⟩ := bound a Q enough
    exact (Security.experiment_dom href hcalls a extra Q).trans h
  · rw [Security.security_below_keygen href hcalls a Q (Nat.lt_of_not_ge enough)]
    exact zero_le

theorem f5_security_of_bounded_ideal (layout : Layout) (image : Program → Riscv.Image)
    (href : F5OutputRefines layout image) (hcalls : Security.F5CallsLowerBound layout image)
    (bound : ∀ (a : Adversary F5Sizes) (Q : Nat),
      Spec.KEYGEN_CALLS ≤ Q → Q < 2 ^ 127 →
      ∃ extra : Finset Query,
        Pr[fun r => r.1 = true ∧ r.2 ≤ Q |
          SecTransfer.idealExperiment (f5Sub layout image) Security.entries a extra] ≤
        (Q : ENNReal) / 2 ^ SECURITY_BITS) :
    (f5Sub layout image).Security := by
  apply f5_security_of_ideal_bound layout image href hcalls
  intro a Q enough
  by_cases small : Q < 2 ^ 127
  · exact bound a Q enough small
  · refine ⟨∅, probEvent_le_one.trans ?_⟩
    rw [SECURITY_BITS, div_eq_mul_inv]
    have h : (2 : ENNReal) ^ (127 : Nat) ≤ (Q : ENNReal) := by
      exact_mod_cast Nat.le_of_not_gt small
    have hn : (2 : ENNReal) ^ (127 : Nat) ≠ 0 := pow_ne_zero _ (by norm_num)
    have ht : (2 : ENNReal) ^ (127 : Nat) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    exact (ENNReal.mul_inv_cancel hn ht).ge.trans (mul_le_mul' h le_rfl)

/-! ### The acyclic public oracle circuit (`decode`, `labelRank`) and private seed circuit -/

def headerField (d : Address) (start width : Nat) : Nat :=
  (d.extractLsb' 0 64).toNat / 2 ^ start % 2 ^ width

def rankAtKind (field : Nat → Nat → Nat) (kind : Nat) : Nat :=
  let roundBase := (11 - field 8 4) * 512
  match kind with
  | 1 => roundBase + 1 + field 24 5
  | 2 => roundBase + 40
  | 3 => roundBase + 41 + (3 - field 20 3) * 64 + field 28 5
  | 4 => roundBase + 40 + (4 - field 20 3) * 64
  | 5 => 6000 + (5 - field 8 4)
  | 6 => 6100 + field 32 8
  | 7 => 6400
  | 8 => 6400 + field 12 4
  | _ => 0

def labelRank (d : Address) : Nat :=
  if headerField d 0 2 ≠ 0 then 0 else rankAtKind (headerField d) (headerField d 2 6)

/-- Omit layouts with an out-of-range dependency or block length `≥ 7`. -/
noncomputable def decode (q : Query) : Option (Frame Address) := by
  classical
  exact (SecBlindGame.decodeFrame q).filter fun f =>
    decide (q.1 < 7 ∧ ∀ p ∈ f.inputs, labelRank p.1 < labelRank f.site)

theorem decode_iff {q : Query} {f : Frame Address} :
    decode q = some f ↔ SecBlindGame.decodeFrame q = some f ∧
      q.1 < 7 ∧ ∀ p ∈ f.inputs, labelRank p.1 < labelRank f.site := by
  simp [decode, Option.filter_eq_some_iff]

/-- Full 256-bit planted answers. -/
def lowHalf (words : Words Address) : BlindCore.Table Address := words

/-- Unused high table (kept for blind-game signature uniformity). -/
def highHalf (_words : Words Address) : SecBlindGame.HighTable Address := fun _ => 0

def seedTag (d : Address) : Bool := headerField d 0 2 == 1

def labels (seedLow : BlindCore.Table Address) (words : Words Address) :
    BlindCore.Table Address := fun d => if seedTag d then seedLow d else lowHalf words d

open private decodeFrame_some Layout.frame from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem decoded_public {q : Query} {f : Frame Address} (h : decode q = some f) :
    tagOf q = 0 ∧ seedTag f.site = false := by
  have hd := (decode_iff.mp h).1
  have tag : tagOf q = 0 := by
    by_contra ht
    rw [SecBlindGame.decodeFrame_nonpublic ht] at hd
    cases hd
  obtain ⟨lay, _, _, rfl⟩ := decodeFrame_some hd
  have field : headerField (address (word0Of q) (queryTree q)) 0 2 = tagOf q := by
    simp [headerField, tagOf, address,
      BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 64 ≤ 64)]
  simp [seedTag, Layout.frame, field, tag]

theorem decoderLaw (E : Finset Query) (seedLow : BlindCore.Table Address) :
    SecFinalTransfer.DecoderLaw E decode labelRank (labels seedLow) where
  causal := by
    intro g g' q frame dec lower
    have eq (p : Address × BlindCore.Label) (mem : p ∈ frame.inputs) :
        labels seedLow g p.1 = labels seedLow g' p.1 := by
      simp only [labels, lowHalf, lower p.1 ((decode_iff.mp dec).2.2 p mem)]
    constructor <;> intro hit p hp
    · rw [← eq p hp]; exact hit p hp
    · rw [eq p hp]; exact hit p hp
  unique := by
    intro g q r f f' hq hr same h h'
    exact Subtype.ext (SecBlindGame.decodeFrame_unique (labels seedLow g) q r f f'
      (decode_iff.mp hq).1 (decode_iff.mp hr).1 same h h')

noncomputable def publicCircuit (E : Finset Query) (seedLow : BlindCore.Table Address) :
    Circuit Address E := SecFinalTransfer.circuitOfDecoder E decode labelRank
      (labels seedLow) (decoderLaw E seedLow)

theorem publicReference_eq (E : Finset Query) (all : structuredQueries ⊆ E)
    (seedLow : BlindCore.Table Address) (g : Words Address) (ordinary : Words E) :
    SecBlindGame.reference decode (labels seedLow g) (highHalf g) (SecTransfer.extend E ∅ ordinary) =
      SecTransfer.extend E ∅ ((publicCircuit E seedLow).overlay g ordinary) := by
  apply SecFinalTransfer.referenceHash_eq_programmed
  · intro q outside
    cases h : decode q with
    | none => rfl
    | some f => exact (outside (all ((SecPlanting.mem_structuredQueries q).mpr (decode_iff.mp h).2.1))).elim
  · exact SecFinalTransfer.circuitOfDecoder_lookup E decode labelRank
      (labels seedLow) (decoderLaw E seedLow) g
  · intro q i frame read dec
    have hi := SecFinalTransfer.circuitOfDecoder_output E decode labelRank
      (labels seedLow) (decoderLaw E seedLow) g q i frame read dec
    subst i
    simp only [labels, (decoded_public dec).2, Bool.false_eq_true, if_false, lowHalf]

theorem publicPlanting {α : Type} (E : Finset Query) (all : structuredQueries ⊆ E)
    (seedLow : BlindCore.Table Address) (run : Hash → ProbComp α) :
    𝒮[($ᵗ Words E) >>= fun base => run (SecTransfer.extend E ∅ base)] =
      𝒮[(do
        let g ← $ᵗ Words Address
        let base ← $ᵗ Words E
        run (SecBlindGame.reference decode (labels seedLow g) (highHalf g)
          (SecTransfer.extend E ∅ base)))] := by
  simp_rw [publicReference_eq E all]
  exact (publicCircuit E seedLow).overlay_draw_bind _

/-! ### Exact `labelRank` formulas for all `F5_2871` site types -/

@[local simp] theorem field_at (hdr tree : BitVec 64) (start width : Nat) :
    headerField (address hdr tree) start width = hdr.toNat / 2 ^ start % 2 ^ width := by
  simp [headerField, address, BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 64 ≤ 64)]

theorem guardRank (ri ow lf st : Nat) (tree : BitVec 64) :
    labelRank (address (w0BgsGuard ri ow lf st) tree) = (11 - ri % 16) * 512 + 1 + st % 32 := by
  have bound : 4 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (lf % 16) + 2 ^ 24 * (st % 32) < 2 ^ 64 := by
    have := Nat.mod_lt ri (by decide : 0 < 16)
    have := Nat.mod_lt ow (by decide : 0 < 256)
    have := Nat.mod_lt lf (by decide : 0 < 16)
    have := Nat.mod_lt st (by decide : 0 < 32)
    omega
  simp only [labelRank, field_at, w0BgsGuard, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  split
  · omega
  · have kind : (4 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (lf % 16) +
        2 ^ 24 * (st % 32)) / 2 ^ 2 % 2 ^ 6 = 1 := by omega
    rw [kind]
    simp only [rankAtKind, field_at, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    omega

theorem leafRank (ri ow lf : Nat) (tree : BitVec 64) :
    labelRank (address (w0BgsLeaf ri ow lf) tree) = (11 - ri % 16) * 512 + 40 := by
  have bound : 8 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (lf % 16) < 2 ^ 64 := by
    have := Nat.mod_lt ri (by decide : 0 < 16)
    have := Nat.mod_lt ow (by decide : 0 < 256)
    have := Nat.mod_lt lf (by decide : 0 < 16)
    omega
  simp only [labelRank, field_at, w0BgsLeaf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  split
  · omega
  · have kind : (8 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (lf % 16)) / 2 ^ 2 % 2 ^ 6 = 2 := by omega
    rw [kind]
    simp only [rankAtKind, field_at, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    omega

theorem edgeRank (ri ow d idx st : Nat) (tree : BitVec 64) :
    labelRank (address (w0BgsEdge ri ow d idx st) tree) =
      (11 - ri % 16) * 512 + 41 + (3 - d % 8) * 64 + st % 32 := by
  have bound : 12 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (d % 8) +
      2 ^ 23 * (idx % 32) + 2 ^ 28 * (st % 32) < 2 ^ 64 := by
    have := Nat.mod_lt ri (by decide : 0 < 16)
    have := Nat.mod_lt ow (by decide : 0 < 256)
    have := Nat.mod_lt d (by decide : 0 < 8)
    have := Nat.mod_lt idx (by decide : 0 < 32)
    have := Nat.mod_lt st (by decide : 0 < 32)
    omega
  simp only [labelRank, field_at, w0BgsEdge, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  split
  · omega
  · have kind : (12 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (d % 8) +
        2 ^ 23 * (idx % 32) + 2 ^ 28 * (st % 32)) / 2 ^ 2 % 2 ^ 6 = 3 := by omega
    rw [kind]
    simp only [rankAtKind, field_at, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    omega

theorem mergeRank (ri ow d p : Nat) (tree : BitVec 64) :
    labelRank (address (w0BgsMerge ri ow d p) tree) =
      (11 - ri % 16) * 512 + 40 + (4 - d % 8) * 64 := by
  have bound : 16 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (d % 8) +
      2 ^ 23 * (p % 16) < 2 ^ 64 := by
    have := Nat.mod_lt ri (by decide : 0 < 16)
    have := Nat.mod_lt ow (by decide : 0 < 256)
    have := Nat.mod_lt d (by decide : 0 < 8)
    have := Nat.mod_lt p (by decide : 0 < 16)
    omega
  simp only [labelRank, field_at, w0BgsMerge, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  split
  · omega
  · have kind : (16 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (d % 8) +
        2 ^ 23 * (p % 16)) / 2 ^ 2 % 2 ^ 6 = 4 := by omega
    rw [kind]
    simp only [rankAtKind, field_at, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    omega

theorem topRank (lvl p : Nat) (tree : BitVec 64) :
    labelRank (address (w0BgsTopMerge lvl p) tree) = 6000 + (5 - lvl % 16) := by
  have bound : 20 + 2 ^ 8 * (lvl % 16) + 2 ^ 12 * (p % 64) < 2 ^ 64 := by
    have := Nat.mod_lt lvl (by decide : 0 < 16)
    have := Nat.mod_lt p (by decide : 0 < 64)
    omega
  simp only [labelRank, field_at, w0BgsTopMerge, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  split
  · omega
  · have kind : (20 + 2 ^ 8 * (lvl % 16) + 2 ^ 12 * (p % 64)) / 2 ^ 2 % 2 ^ 6 = 5 := by omega
    rw [kind]
    simp only [rankAtKind, field_at, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    omega

theorem wotsRank (l lf c st : Nat) (tree : BitVec 64) :
    labelRank (address (w0WotsStep l lf c st) tree) = 6100 + st % 256 := by
  have bound : 24 + 2 ^ 8 * (l % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (c % 256) +
      2 ^ 32 * (st % 256) < 2 ^ 64 := by
    have := Nat.mod_lt l (by decide : 0 < 16)
    have := Nat.mod_lt lf (by decide : 0 < 4096)
    have := Nat.mod_lt c (by decide : 0 < 256)
    have := Nat.mod_lt st (by decide : 0 < 256)
    omega
  simp only [labelRank, field_at, w0WotsStep, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  split
  · omega
  · have kind : (24 + 2 ^ 8 * (l % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (c % 256) +
        2 ^ 32 * (st % 256)) / 2 ^ 2 % 2 ^ 6 = 6 := by omega
    rw [kind]
    simp only [rankAtKind, field_at, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    omega

theorem compressRank (l lf : Nat) (tree : BitVec 64) :
    labelRank (address (w0WotsCompress l lf tree) tree) = 6400 := by
  have bound : 28 + 2 ^ 8 * (l % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (tree.toNat % 2 ^ 40) < 2 ^ 64 := by
    have := Nat.mod_lt l (by decide : 0 < 16)
    have := Nat.mod_lt lf (by decide : 0 < 4096)
    have := Nat.mod_lt tree.toNat (by decide : 0 < 2 ^ 40)
    omega
  simp only [labelRank, field_at, w0WotsCompress, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  split
  · omega
  · have kind : (28 + 2 ^ 8 * (l % 16) + 2 ^ 12 * (lf % 4096) +
        2 ^ 24 * (tree.toNat % 2 ^ 40)) / 2 ^ 2 % 2 ^ 6 = 7 := by omega
    rw [kind]; rfl

theorem xmssRank (l ht p : Nat) (tree : BitVec 64) :
    labelRank (address (w0XmssNode l ht p) tree) = 6400 + ht % 16 := by
  have bound : 32 + 2 ^ 8 * (l % 16) + 2 ^ 12 * (ht % 16) + 2 ^ 16 * (p % 4096) < 2 ^ 64 := by
    have := Nat.mod_lt l (by decide : 0 < 16)
    have := Nat.mod_lt ht (by decide : 0 < 16)
    have := Nat.mod_lt p (by decide : 0 < 4096)
    omega
  simp only [labelRank, field_at, w0XmssNode, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  split
  · omega
  · have kind : (32 + 2 ^ 8 * (l % 16) + 2 ^ 12 * (ht % 16) + 2 ^ 16 * (p % 4096)) / 2 ^ 2 % 2 ^ 6 = 8 := by omega
    rw [kind]
    simp only [rankAtKind, field_at, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    omega

theorem seedBgsRank (ri ow lf : Nat) (tree : BitVec 64) :
    labelRank (address (w0PrfBgs ri ow lf) tree) = 0 := by
  have tag := tagOf_reqPrfBgs ri ow lf tree (0#64, 0#64)
  simp only [tagOf, reqPrfBgs, word0Of_qBlock1] at tag
  simp [labelRank, field_at, tag]

theorem seedWotsRank (l lf c : Nat) (tree : BitVec 64) :
    labelRank (address (w0PrfWots l lf c) tree) = 0 := by
  have tag := tagOf_reqPrfWots l lf c tree (0#64, 0#64)
  simp only [tagOf, reqPrfWots, word0Of_qBlock1] at tag
  simp [labelRank, field_at, tag]

/-! ### Seed circuit and `seededReference` -/

def seedHeader (i : Address) : BitVec 64 := i.extractLsb' 0 64

def seedWire (sk : SecretKey) (i : Address) : Query :=
  qBlock1 (seedHeader i) (i.extractLsb' 64 64) (skSeedOf sk).1 (skSeedOf sk).2 0#64 0#64 0#64 0#64

theorem seedWire_injective (sk : SecretKey) : Function.Injective (seedWire sk) := by
  intro i j eq
  have words := SecCodec.qBlock1_words eq
  apply (BlindCore.splitWord 64 64).injective
  change (i.extractLsb' 0 64, i.extractLsb' 64 64) = (j.extractLsb' 0 64, j.extractLsb' 64 64)
  exact Prod.ext words.1 words.2.1

theorem seedWire_tag (sk : SecretKey) (i : Address) :
    tagOf (seedWire sk i) = (seedHeader i).toNat % 4 := by
  simp only [tagOf, seedWire, word0Of_qBlock1]

noncomputable def seedCircuit (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) : Circuit Address E := by
  classical
  refine ⟨fun _ => 0, fun _ i => if (seedHeader i).toNat % 4 = 1 then
    some ⟨seedWire sk i, all ((SecPlanting.mem_structuredQueries _).mpr (show 0 < 7 by decide))⟩
    else none, fun _ _ _ _ => rfl, ?_⟩
  intro _ _ i j q hi hj
  split at hi <;> split at hj <;> try contradiction
  exact seedWire_injective sk (congrArg Subtype.val ((Option.some.inj hi).trans (Option.some.inj hj).symm))

theorem seedCircuit_request (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds : Words Address) {i : Address} {q : E}
    (h : (seedCircuit E all sk).request seeds i = some q) :
    seedWire sk i = q.val ∧ tagOf q.val = 1 := by
  dsimp only [seedCircuit] at h
  split at h
  next tag =>
    have he := congrArg Subtype.val (Option.some.inj h)
    exact ⟨he, by rw [← he, seedWire_tag, tag]⟩
  next => cases h

theorem seedCircuit_read (E : Finset Query) (all : structuredQueries ⊆ E) (sk : SecretKey)
    (seeds : Words Address) (base : Words E) (i : Address) (tag : (seedHeader i).toNat % 4 = 1) :
    SecTransfer.extend E ∅ ((seedCircuit E all sk).overlay seeds base) (seedWire sk i) = seeds i := by
  let q : E := ⟨seedWire sk i, all ((SecPlanting.mem_structuredQueries _).mpr (show 0 < 7 by decide))⟩
  change SecTransfer.extend E ∅ ((seedCircuit E all sk).overlay seeds base) q.val = seeds i
  apply Circuit.extend_at
  simp only [seedCircuit, if_pos tag, q]

noncomputable def seededReference (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E) : Hash :=
  SecBlindGame.reference decode (labels (lowHalf seeds) g) (highHalf g)
    (SecTransfer.extend E ∅ ((seedCircuit E all sk).overlay seeds base))

theorem seedPlanting {α : Type} (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (run : Hash → ProbComp α) :
    𝒮[($ᵗ Words E) >>= fun base => run (SecTransfer.extend E ∅ base)] =
      𝒮[(do
        let seeds ← $ᵗ Words Address
        let g ← $ᵗ Words Address
        let base ← $ᵗ Words E
        run (seededReference E all sk seeds g base))] := by
  let S := seedCircuit E all sk
  rw [S.overlay_draw_bind (fun base => run (SecTransfer.extend E ∅ base))]
  apply evalSPMF_bind_congr' _
  intro seeds
  let C := publicCircuit E (lowHalf seeds)
  rw [C.overlay_draw_bind (fun base => run (SecTransfer.extend E ∅ (S.overlay seeds base)))]
  apply evalSPMF_bind_congr' _
  intro rows
  apply evalSPMF_bind_congr' _
  intro base
  have disjoint (i j q) (plant : C.request rows i = some q) (seed : S.request seeds j = some q) : False := by
    obtain ⟨f, decoded, _⟩ :=
      (SecFinalTransfer.circuitOfDecoder_lookup E _ _ _ (decoderLaw E (lowHalf seeds)) rows q).mp ⟨i, plant⟩
    have ht := (decoded_public decoded).1
    rw [(seedCircuit_request E all sk seeds seed).2] at ht
    cases ht
  rw [C.overlay_comm S rows seeds base disjoint]
  rw [seededReference, publicReference_eq E all]

/-! ### Acyclic decoding theorems for every `F5_2871` public frame -/

theorem rowCap_bounds (ri d : Nat) (hd : d < rowDepth ri) :
    0 < rowCap ri d ∧ rowCap ri d ≤ 11 := by
  by_cases h0 : ri = 0
  · subst h0; have : d < 4 := hd; interval_cases d <;> decide
  · by_cases h5 : ri = 5
    · subst h5; have : d < 4 := hd; interval_cases d <;> decide
    · by_cases h11 : ri = 11
      · subst h11; have : d < 3 := hd; interval_cases d <;> decide
      · have : d < 4 := by simp [rowDepth, h11] at hd; exact hd
        interval_cases d <;> simp [rowCap, h0, h5, h11, capListGL]

theorem decodeGuard (ri ow lf st : Nat) (hri : ri < 12) (how : ow < 256)
    (hlf : lf < 16) (hst : st < 32) (tree : BitVec 64) (x : NodeC) :
    decode (reqBgsGuard ri ow lf st tree x) = some
      ⟨address (w0BgsGuard ri ow lf st) tree, [(guardAt ri ow lf st tree, .chain x)]⟩ := by
  refine decode_iff.mpr ⟨SecBlindGame.decode_bgsGuard ri ow lf st (by omega) how hlf hst tree x,
    by change 0 < 7; decide, ?_⟩
  intro p mem
  rw [List.mem_singleton] at mem; subst p
  simp only [guardRank, guardAt, Nat.mod_eq_of_lt (show ri < 16 by omega), Nat.mod_eq_of_lt hst]
  split
  · rw [seedBgsRank]; omega
  · rw [guardRank, Nat.mod_eq_of_lt (show ri < 16 by omega), Nat.mod_eq_of_lt (show st - 1 < 32 by omega)]
    omega

theorem decodeLeaf (ri ow lf : Nat) (hri : ri < 12) (how : ow < 256) (hlf : lf < 16)
    (tree : BitVec 64) (g c : NodeC)
    (valid : ri = 5 ∨ (ri = 11 ∧ c = zeroNodeC) ∨ (ri < 11 ∧ ri ≠ 5 ∧ g = zeroNodeC)) :
    decode (reqBgsLeaf ri ow lf tree g c) = some
      ⟨address (w0BgsLeaf ri ow lf) tree, SecBlindGame.leafInputs ri ow lf tree g c⟩ := by
  refine decode_iff.mpr ⟨SecBlindGame.decode_bgsLeaf ri ow lf hri how hlf tree g c valid,
    by change 0 < 7; decide, ?_⟩
  intro p mem
  have hr : ri < 16 := by omega
  rcases valid with rfl | ⟨rfl, rfl⟩ | ⟨hlt11, hne5, rfl⟩
  · simp only [SecBlindGame.leafInputs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · rw [show rowCap 5 4 = 7 by decide]
      simp only [guardAt, show (7 : Nat) ≠ 0 by decide, ↓reduceIte, guardRank, leafRank]
      omega
    · simp only [ownerAt, rowDepth, show (0 : Nat) ≠ 4 by decide, show (6 : Nat) ≠ 11 by decide,
        ↓reduceIte, mergeRank, leafRank]
      decide
  · simp only [SecBlindGame.leafInputs, show (11 : Nat) ≠ 5 by decide, ↓reduceIte, List.mem_singleton] at mem
    subst p
    rw [show rowCap 11 3 = 14 by decide]
    simp only [guardAt, show (14 : Nat) ≠ 0 by decide, ↓reduceIte, guardRank, leafRank]
    omega
  · have hne11 : ri ≠ 11 := by omega
    simp only [SecBlindGame.leafInputs, hne5, hne11, ↓reduceIte, List.mem_singleton] at mem
    subst p
    have hnd : 0 ≠ rowDepth (ri + 1) := by unfold rowDepth; split <;> decide
    simp only [ownerAt, hnd, ↓reduceIte, mergeRank, leafRank,
      Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (show ri + 1 < 16 by omega)]
    omega

theorem decodeEdge (ri ow d idx st : Nat) (hri : ri < 12) (how : ow < 256) (hd : d < rowDepth ri)
    (hidx : idx < 32) (hst : st < 32) (tree : BitVec 64) (x : NodeC) :
    decode (reqBgsEdge ri ow d idx st tree x) = some
      ⟨address (w0BgsEdge ri ow d idx st) tree, [(edgeAt ri ow d idx st tree, .chain x)]⟩ := by
  have hd4 : d < 4 := by unfold rowDepth at hd; split at hd <;> omega
  refine decode_iff.mpr ⟨SecBlindGame.decode_bgsEdge ri ow d idx st (by omega) how (by omega) hidx hst tree x,
    by change 0 < 7; decide, ?_⟩
  intro p mem
  rw [List.mem_singleton] at mem; subst p
  have hr : ri < 16 := by omega
  simp only [edgeAt, edgeRank, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (show d < 8 by omega), Nat.mod_eq_of_lt hst]
  split
  · unfold ownerAt
    split
    · rw [leafRank, Nat.mod_eq_of_lt hr]; omega
    · rw [mergeRank, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (show d + 1 < 8 by omega)]; omega
  · rw [edgeRank, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (show d < 8 by omega),
      Nat.mod_eq_of_lt (show st - 1 < 32 by omega)]
    omega

theorem decodeMerge (ri ow d p : Nat) (hri : ri < 12) (how : ow < 256) (hd : d < rowDepth ri)
    (hp : p < 16) (tree : BitVec 64) (x y : NodeC) :
    decode (reqBgsMerge ri ow d p tree x y) = some
      ⟨address (w0BgsMerge ri ow d p) tree, SecBlindGame.mergeInputs ri ow d p tree x y⟩ := by
  have hd4 : d < 4 := by unfold rowDepth at hd; split at hd <;> omega
  refine decode_iff.mpr ⟨SecBlindGame.decode_bgsMerge ri ow d p (by omega) how (by omega) hp hd tree x y,
    by change 0 < 7; decide, ?_⟩
  have cap := rowCap_bounds ri d hd
  have hn : rowCap ri d ≠ 0 := by omega
  have hr : ri < 16 := by omega
  have h8 : d < 8 := by omega
  have st : rowCap ri d - 1 < 32 := by omega
  intro a mem
  simp only [SecBlindGame.mergeInputs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;>
    simp only [edgeAt, hn, if_false, edgeRank, mergeRank, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt h8,
      Nat.mod_eq_of_lt st] <;> omega

theorem decodeTop5 (p : Nat) (hp : p < 16) (tree : BitVec 64) (x y : NodeC) :
    decode (reqBgsTopMerge5 p tree x y) = some
      ⟨address (w0BgsTopMerge 5 p) tree,
        [(topAt 5 (2 * p) tree, .chain x), (topAt 5 (2 * p + 1) tree, .chain y)]⟩ := by
  refine decode_iff.mpr ⟨SecBlindGame.decode_bgsTopMerge5 p hp tree x y, by change 0 < 7; decide, ?_⟩
  intro a mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;>
    simp only [topAt, ↓reduceIte, ownerAt, rowDepth, show (0 : Nat) ≠ 4 by decide,
      show (0 : Nat) ≠ 11 by decide, mergeRank, topRank] <;> decide

theorem decodeTop (lvl p : Nat) (hlvl : lvl < 4) (hp : p < 2 ^ lvl)
    (tree : BitVec 64) (x y : NodeM) :
    decode (reqBgsTopMerge lvl p tree x y) = some
      ⟨address (w0BgsTopMerge lvl p) tree,
        [(topAt (lvl + 1) (2 * p) tree, .merkle x), (topAt (lvl + 1) (2 * p + 1) tree, .merkle y)]⟩ := by
  refine decode_iff.mpr ⟨SecBlindGame.decode_bgsTopMerge lvl p hlvl hp tree x y, by change 0 < 7; decide, ?_⟩
  have hl : lvl < 16 := by omega
  have hw : (if lvl + 1 = 4 then 5 else lvl + 1) < 16 := by split_ifs <;> omega
  have hne5 : lvl + 1 ≠ 5 := by omega
  intro a mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;>
    (simp only [topAt, hne5, ↓reduceIte, topRank, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hw]; split_ifs <;> omega)

theorem decodeWots (l lf c st : Nat) (hl : l < 16) (hlf : lf < 4096)
    (hc : c < 256) (hst : st < 256) (tree : BitVec 64) (x : NodeC) :
    decode (reqWotsStep l lf c st tree x) = some
      ⟨address (w0WotsStep l lf c st) tree, [(chainAt l lf c st tree, .chain x)]⟩ := by
  refine decode_iff.mpr ⟨SecBlindGame.decode_wotsStep l lf c st hl hlf hc hst tree x, by change 0 < 7; decide, ?_⟩
  intro p mem
  rw [List.mem_singleton] at mem; subst p
  rw [wotsRank, Nat.mod_eq_of_lt hst, chainAt]
  split
  · rw [seedWotsRank]; omega
  · rw [wotsRank, Nat.mod_eq_of_lt (show st - 1 < 256 by omega)]; omega

theorem decodeXmss (l ht p : Nat) (hl : l < 16) (hht : ht < 16) (hp : p < 4096)
    (valid : SecBlindGame.ValidXmssMerge l ht p) (tree : BitVec 64) (x y : NodeM) :
    decode (reqXmssNode l ht p tree x y) = some
      ⟨address (w0XmssNode l ht p) tree,
        [(xmssAt l (ht - 1) (2 * p) tree, .merkle x), (xmssAt l (ht - 1) (2 * p + 1) tree, .merkle y)]⟩ := by
  refine decode_iff.mpr ⟨SecBlindGame.decode_xmssNode l ht p hl hht hp valid tree x y, by change 0 < 7; decide, ?_⟩
  have nonzero : ht ≠ 0 := by
    unfold SecBlindGame.ValidXmssMerge at valid
    split at valid
    · exact Nat.ne_of_gt valid.1
    · exact valid.elim
  have lower (i : Nat) : labelRank (xmssAt l (ht - 1) i tree) < labelRank (address (w0XmssNode l ht p) tree) := by
    rw [xmssRank, Nat.mod_eq_of_lt hht, xmssAt]
    split
    · rw [compressRank]; omega
    · rw [xmssRank, Nat.mod_eq_of_lt (show ht - 1 < 16 by omega)]; omega
  intro a mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> exact lower _

theorem decodeCompress (l : Fin 4) (lf : Nat) (hlf : lf < 4096) (tree : BitVec 64)
    (htree : tree.toNat < 2 ^ 40) (xs : Fin (htL l) → NodeC) :
    decode (reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree xs) = some
      ⟨address (w0WotsCompress l.val lf tree) tree, (List.finRange (htL l)).map fun i =>
        (chainAt l.val lf i.val (htW l - 1) tree, .chain (xs i))⟩ := by
  refine decode_iff.mpr ⟨SecBlindGame.decode_wotsCompress l lf hlf tree htree xs,
    by unfold reqWotsCompress; exact (by decide : (5 : Nat) < 7), ?_⟩
  intro p mem
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
  rw [compressRank, chainAt]
  split
  · rw [seedWotsRank]; decide
  · rw [wotsRank]
    have hn : (htW l - 1 - 1) % 256 < 256 := Nat.mod_lt _ (by decide)
    omega

/-! ### Planted-table agreement for keygen, WOTS, XMSS, and 12-round BGS -/

theorem publicAnswer (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E)
    {q : Query} {f : Frame Address} (decoded : decode q = some f)
    (matched : f.Matches (labels (lowHalf seeds) g)) :
    seededReference E all sk seeds g base q = labels (lowHalf seeds) g f.site := by
  simp only [seededReference, SecBlindGame.reference, decoded, if_pos matched]

theorem prfWots_planted (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E)
    (l : Fin 4) (lf c : Nat) (tree : BitVec 64) :
    let h := seededReference E all sk seeds g base
    loNodeC (h (reqPrfWots l.val lf c tree (skSeedOf sk))) =
      loNodeC (labels (lowHalf seeds) g (chainAt l.val lf c 0 tree)) := by
  let d := address (w0PrfWots l.val lf c) tree
  let q := reqPrfWots l.val lf c tree (skSeedOf sk)
  have no : tagOf q ≠ 0 := by rw [show tagOf q = 1 from tagOf_reqPrfWots ..]; decide
  have wire : seedWire sk d = q := by
    simp only [seedWire, d, seedHeader, address, q, reqPrfWots,
      BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 64 ≤ 64),
      BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 64),
      Nat.sub_self, BitVec.extractLsb'_eq_self]
  have tag : (seedHeader d).toNat % 4 = 1 := by
    rw [← seedWire_tag sk, wire]; exact tagOf_reqPrfWots ..
  have seed : seedTag d = true := by
    have field : headerField d 0 2 = (seedHeader d).toNat % 4 := by
      change (seedHeader d).toNat / 1 % 4 = _; rw [Nat.div_one]
    rw [seedTag, field, tag]; decide
  have unframed : decode q = none := by simp only [decode, SecBlindGame.decodeFrame_nonpublic no, Option.filter_none]
  change loNodeC (seededReference E all sk seeds g base q) = loNodeC (labels (lowHalf seeds) g d)
  rw [seededReference, SecBlindGame.reference, unframed, ← wire, seedCircuit_read E all sk seeds base d tag]
  simp only [labels, seed, if_true, lowHalf]

theorem wots_planted (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E)
    (l : Fin 4) (lf c : Nat) (tree : BitVec 64) (hlf : lf < 4096) (hc : c < 256)
    (n : Nat) (hn : n ≤ 256) :
    let h := seededReference E all sk seeds g base
    wotsChainF h l lf c tree 0 (loNodeC (h (reqPrfWots l.val lf c tree (skSeedOf sk)))) n =
      loNodeC (labels (lowHalf seeds) g (chainAt l.val lf c n tree)) := by
  let h := seededReference E all sk seeds g base
  induction n with
  | zero => exact prfWots_planted E all sk seeds g base l lf c tree
  | succ n ih =>
    let x := wotsChainF h l lf c tree 0 (loNodeC (h (reqPrfWots l.val lf c tree (skSeedOf sk)))) n
    let d := address (w0WotsStep l.val lf c n) tree
    let inp := chainAt l.val lf c n tree
    let q := reqWotsStep l.val lf c n tree x
    have read : decode q = some ⟨d, [(inp, .chain x)]⟩ :=
      decodeWots l.val lf c n (l.isLt.trans (by decide)) hlf hc (by omega) tree x
    have known : (Frame.mk d [(inp, .chain x)]).Matches (labels (lowHalf seeds) g) := by
      intro p hp; rw [List.mem_singleton] at hp; subst p; exact (ih (by omega)).symm
    have label := publicAnswer E all sk seeds g base read known
    change wotsChainF h l lf c tree 0 _ (n + 1) = _
    rw [← wotsChainF_add, Nat.zero_add]
    exact congrArg loNodeC label

theorem htTreeAddr_toNat_lt (pos : Nat) (l : Fin 4) (hpos : pos < BGS_POS) :
    (htTreeAddr pos l).toNat < 2 ^ 40 := by
  unfold htTreeAddr
  rw [BitVec.toNat_ofNat]
  have h1 : pos / 2 ^ (htShift l + htH l) < 2 ^ 37 := by
    have : pos < 2 ^ 37 := hpos
    exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) this
  have h2 : pos / 2 ^ (htShift l + htH l) < 2 ^ 64 := h1.trans (by decide)
  rw [Nat.mod_eq_of_lt h2]
  exact h1.trans (by decide)

theorem wots_leaf_planted (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E)
    (l : Fin 4) (lf : Nat) (tree : BitVec 64) (hlf : lf < 4096) (htree : tree.toNat < 2 ^ 40) :
    let h := seededReference E all sk seeds g base
    wotsLeafF h (skSeedOf sk) l tree lf =
      loNodeM (labels (lowHalf seeds) g (xmssAt l.val 0 lf tree)) := by
  let h := seededReference E all sk seeds g base
  let ends (i : Fin (htL l)) :=
    wotsChainF h l lf i.val tree 0 (loNodeC (h (reqPrfWots l.val lf i.val tree (skSeedOf sk)))) (htW l - 1)
  let q := reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree ends
  let d := address (w0WotsCompress l.val lf tree) tree
  let f : Frame Address := ⟨d, (List.finRange (htL l)).map fun i =>
    (chainAt l.val lf i.val (htW l - 1) tree, .chain (ends i))⟩
  have read : decode q = some f := decodeCompress l lf hlf tree htree ends
  have known : f.Matches (labels (lowHalf seeds) g) := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact (wots_planted E all sk seeds g base l lf i.val tree hlf
      (i.isLt.trans_le ((htL_le_23 l).trans (by decide)))
      (htW l - 1) (by fin_cases l <;> decide)).symm
  change loNodeM (h q) = loNodeM (labels (lowHalf seeds) g d)
  exact congrArg loNodeM (publicAnswer E all sk seeds g base read known)

theorem xmss_planted (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E)
    (l : Fin 4) (tree : BitVec 64) (htree : tree.toNat < 2 ^ 40)
    (k p : Nat) (hk : k ≤ htH l) (hp : p < 2 ^ (htH l - k)) :
    let h := seededReference E all sk seeds g base
    xmssNodeMF h (skSeedOf sk) l tree k p =
      loNodeM (labels (lowHalf seeds) g (xmssAt l.val k p tree)) := by
  let h := seededReference E all sk seeds g base
  let canon := xmssNodeMF h (skSeedOf sk) l tree
  let label := labels (lowHalf seeds) g
  have height : htH l ≤ 10 := by fin_cases l <;> decide
  have pow10 : 2 ^ htH l ≤ 1024 := by fin_cases l <;> decide
  induction k generalizing p with
  | zero =>
    have hp' : p < 4096 := hp.trans_le (pow10.trans (by decide))
    exact wots_leaf_planted E all sk seeds g base l p tree hp' htree
  | succ k ih =>
    have hsub : htH l - k = (htH l - (k + 1)) + 1 := by omega
    have right : 2 * p + 1 < 2 ^ (htH l - k) := by rw [hsub, pow_succ]; omega
    have left : 2 * p < 2 ^ (htH l - k) := by omega
    have valid : SecBlindGame.ValidXmssMerge l.val (k + 1) p := by
      simpa only [SecBlindGame.ValidXmssMerge, dif_pos l.isLt, Fin.eta, Nat.add_sub_cancel]
        using (show 0 < k + 1 ∧ k + 1 ≤ htH l ∧ 2 * p + 1 < 2 ^ (htH l - k) from ⟨by omega, hk, right⟩)
    let x := canon k (2 * p)
    let y := canon k (2 * p + 1)
    let req := reqXmssNode l.val (k + 1) p tree x y
    let d := address (w0XmssNode l.val (k + 1) p) tree
    let f : Frame Address := ⟨d, [(xmssAt l.val k (2 * p) tree, .merkle x),
      (xmssAt l.val k (2 * p + 1) tree, .merkle y)]⟩
    have pSmall : p < 4096 :=
      hp.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le ..)).trans (pow10.trans (by decide)))
    have read : decode req = some f := by
      simpa only [Nat.add_sub_cancel] using
        decodeXmss l.val (k + 1) p (l.isLt.trans (by decide)) (by omega) pSmall valid tree x y
    have known : f.Matches label := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact (ih _ (by omega) left).symm
      · obtain rfl := List.mem_singleton.mp ha
        exact (ih _ (by omega) right).symm
    change xmssNodeMF h (skSeedOf sk) l tree (k + 1) p = _
    rw [xmssNodeMF, xmssAt, if_neg (Nat.succ_ne_zero k)]
    exact congrArg loNodeM (publicAnswer E all sk seeds g base read known)

theorem xmss_root_planted (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E)
    (l : Fin 4) (tree : BitVec 64) (htree : tree.toNat < 2 ^ 40) :
    let h := seededReference E all sk seeds g base
    xmssRoot256F h (skSeedOf sk) l tree = labels (lowHalf seeds) g (xmssAt l.val (htH l) 0 tree) := by
  let h := seededReference E all sk seeds g base
  have hH := htH_pos l
  have hsub : htH l - (htH l - 1) = 1 := by omega
  let x := xmssNodeMF h (skSeedOf sk) l tree (htH l - 1) 0
  let y := xmssNodeMF h (skSeedOf sk) l tree (htH l - 1) 1
  have valid : SecBlindGame.ValidXmssMerge l.val (htH l) 0 := by
    simpa only [SecBlindGame.ValidXmssMerge, dif_pos l.isLt, Fin.eta, hsub]
      using (show 0 < htH l ∧ htH l ≤ htH l ∧ 2 * 0 + 1 < 2 ^ 1 from ⟨hH, le_rfl, by decide⟩)
  have read := decodeXmss l.val (htH l) 0 (l.isLt.trans (by decide))
    (by fin_cases l <;> decide) (by decide) valid tree x y
  have known : (Frame.mk (address (w0XmssNode l.val (htH l) 0) tree)
      [(xmssAt l.val (htH l - 1) (2 * 0) tree, .merkle x),
        (xmssAt l.val (htH l - 1) (2 * 0 + 1) tree, .merkle y)]).Matches (labels (lowHalf seeds) g) := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (xmss_planted E all sk seeds g base l tree htree (htH l - 1) 0 (by omega) (by rw [hsub]; decide)).symm
    · obtain rfl := List.mem_singleton.mp ha
      exact (xmss_planted E all sk seeds g base l tree htree (htH l - 1) 1 (by omega) (by rw [hsub]; decide)).symm
  have top : xmssAt l.val (htH l) 0 tree = address (w0XmssNode l.val (htH l) 0) tree := by
    unfold xmssAt; rw [if_neg (by omega)]
  rw [top]
  exact publicAnswer E all sk seeds g base read known

abbrev keygenRoot : Address := xmssAt 3 (htH 3) 0 (0#64)

theorem keygen_planted (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E) :
    keygenF (seededReference E all sk seeds g base) sk =
      packNode16 (merkleWords (labels (lowHalf seeds) g keygenRoot)) := by
  unfold keygenF merkleWords
  exact congrArg (fun n => packNode16 (packNodeM n))
    (xmss_planted E all sk seeds g base 3 (0#64) (by decide) 8 0 (by decide) (by decide))

theorem prfBgs_planted (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E)
    (ri ow lf : Nat) (tree : BitVec 64) :
    let h := seededReference E all sk seeds g base
    loNodeC (h (reqPrfBgs ri ow lf tree (skSeedOf sk))) =
      loNodeC (labels (lowHalf seeds) g (guardAt ri ow lf 0 tree)) := by
  let d := address (w0PrfBgs ri ow lf) tree
  let q := reqPrfBgs ri ow lf tree (skSeedOf sk)
  have no : tagOf q ≠ 0 := by rw [show tagOf q = 1 from tagOf_reqPrfBgs ..]; decide
  have wire : seedWire sk d = q := by
    simp only [seedWire, d, seedHeader, address, q, reqPrfBgs,
      BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 64 ≤ 64),
      BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 64),
      Nat.sub_self, BitVec.extractLsb'_eq_self]
  have tag : (seedHeader d).toNat % 4 = 1 := by
    rw [← seedWire_tag sk, wire]; exact tagOf_reqPrfBgs ..
  have seed : seedTag d = true := by
    have field : headerField d 0 2 = (seedHeader d).toNat % 4 := by
      change (seedHeader d).toNat / 1 % 4 = _; rw [Nat.div_one]
    rw [seedTag, field, tag]; decide
  have unframed : decode q = none := by simp only [decode, SecBlindGame.decodeFrame_nonpublic no, Option.filter_none]
  change loNodeC (seededReference E all sk seeds g base q) = loNodeC (labels (lowHalf seeds) g d)
  rw [seededReference, SecBlindGame.reference, unframed, ← wire, seedCircuit_read E all sk seeds base d tag]
  simp only [labels, seed, if_true, lowHalf]

theorem guard_planted (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E)
    (ri ow lf : Nat) (tree : BitVec 64) (hr : ri < 12) (ho : ow < 256) (hlf : lf < 16)
    (n : Nat) (hn : n ≤ 32) :
    let h := seededReference E all sk seeds g base
    bgsGuardChainF h ri ow lf tree 0 (loNodeC (h (reqPrfBgs ri ow lf tree (skSeedOf sk)))) n =
      loNodeC (labels (lowHalf seeds) g (guardAt ri ow lf n tree)) := by
  let h := seededReference E all sk seeds g base
  induction n with
  | zero => exact prfBgs_planted E all sk seeds g base ri ow lf tree
  | succ n ih =>
    let x := bgsGuardChainF h ri ow lf tree 0 (loNodeC (h (reqPrfBgs ri ow lf tree (skSeedOf sk)))) n
    let d := address (w0BgsGuard ri ow lf n) tree
    let inp := guardAt ri ow lf n tree
    let q := reqBgsGuard ri ow lf n tree x
    have read : decode q = some ⟨d, [(inp, .chain x)]⟩ :=
      decodeGuard ri ow lf n hr ho hlf (by omega) tree x
    have known : (Frame.mk d [(inp, .chain x)]).Matches (labels (lowHalf seeds) g) := by
      intro p hp; rw [List.mem_singleton] at hp; subst p; exact (ih (by omega)).symm
    have label := publicAnswer E all sk seeds g base read known
    change bgsGuardChainF h ri ow lf tree 0 _ (n + 1) = _
    rw [← bgsGuardChainF_add, Nat.zero_add]
    exact congrArg loNodeC label

theorem edge_planted (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E)
    (ri ow d i : Nat) (tree : BitVec 64) (hr : ri < 12) (ho : ow < 256) (hd : d < rowDepth ri) (hi : i < 32)
    (start : NodeC)
    (source : start = loNodeC (labels (lowHalf seeds) g (ownerAt ri ow (d + 1) i tree)))
    (n : Nat) (hn : n ≤ 32) :
    bgsEdgeChainF (seededReference E all sk seeds g base) ri ow d i tree 0 start n =
      loNodeC (labels (lowHalf seeds) g (edgeAt ri ow d i n tree)) := by
  let h := seededReference E all sk seeds g base
  induction n with
  | zero => exact source
  | succ n ih =>
    let x := bgsEdgeChainF h ri ow d i tree 0 start n
    let out := address (w0BgsEdge ri ow d i n) tree
    let inp := edgeAt ri ow d i n tree
    let q := reqBgsEdge ri ow d i n tree x
    have read : decode q = some ⟨out, [(inp, .chain x)]⟩ :=
      decodeEdge ri ow d i n hr ho hd hi (by omega) tree x
    have known : (Frame.mk out [(inp, .chain x)]).Matches (labels (lowHalf seeds) g) := by
      intro p hp; rw [List.mem_singleton] at hp; subst p; exact (ih (by omega)).symm
    have label := publicAnswer E all sk seeds g base read known
    change bgsEdgeChainF h ri ow d i tree 0 start (n + 1) = _
    rw [← bgsEdgeChainF_add, Nat.zero_add]
    exact congrArg loNodeC label

theorem bgsSubtree_planted (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E)
    (ri ow : Nat) (tree : BitVec 64) (hr : ri < 12) (ho : ow < 256)
    (next : Nat → NodeC)
    (nextLabel : ∀ i < 2 ^ rowDepth ri, ri < 11 →
      next i = loNodeC (labels (lowHalf seeds) g (ownerAt (ri + 1) ((ow % 16) * 16 + i) 0 0 tree)))
    (endRound : ri = 11 → ∀ i, next i = zeroNodeC)
    (k p : Nat) (hk : k ≤ rowDepth ri) (hp : p < 2 ^ (rowDepth ri - k)) :
    let h := seededReference E all sk seeds g base
    bgsSubtreeF h (skSeedOf sk) tree ri ow next k p =
      loNodeC (labels (lowHalf seeds) g (ownerAt ri ow (rowDepth ri - k) p tree)) := by
  let h := seededReference E all sk seeds g base
  let label := labels (lowHalf seeds) g
  have hD : rowDepth ri ≤ 4 := by unfold rowDepth; split <;> decide
  induction k generalizing p with
  | zero =>
    have hp16 : p < 16 := hp.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hD)
    let gTop := if rowHasGuard ri then
      bgsGuardChainF h ri ow p tree 0 (loNodeC (h (reqPrfBgs ri ow p tree (skSeedOf sk)))) (rowCap ri (rowDepth ri))
    else zeroNodeC
    let q := reqBgsLeaf ri ow p tree gTop (next p)
    let f : Frame Address := ⟨address (w0BgsLeaf ri ow p) tree, SecBlindGame.leafInputs ri ow p tree gTop (next p)⟩
    have hvalid : ri = 5 ∨ (ri = 11 ∧ next p = zeroNodeC) ∨ (ri < 11 ∧ ri ≠ 5 ∧ gTop = zeroNodeC) := by
      by_cases h5 : ri = 5
      · exact Or.inl h5
      · by_cases h11 : ri = 11
        · exact Or.inr (Or.inl ⟨h11, endRound h11 p⟩)
        · exact Or.inr (Or.inr ⟨by omega, h5, by simp [gTop, rowHasGuard, h5, h11]⟩)
    have read : decode q = some f := decodeLeaf ri ow p hr ho hp16 tree gTop (next p) hvalid
    have known : f.Matches label := by
      intro inp mem
      rcases hvalid with rfl | ⟨rfl, _⟩ | ⟨hlt11, hne5, _⟩
      · simp only [f, SecBlindGame.leafInputs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl
        · have hg := guard_planted E all sk seeds g base 5 ow p tree (by decide) ho hp16 (rowCap 5 4) (by decide)
          have hgt : gTop = bgsGuardChainF h 5 ow p tree 0
              (loNodeC (h (reqPrfBgs 5 ow p tree (skSeedOf sk)))) (rowCap 5 4) := rfl
          change loNodeC (label (guardAt 5 ow p (rowCap 5 4) tree)) = gTop
          rw [hgt]; exact hg.symm
        · exact (nextLabel p hp (by decide)).symm
      · simp only [f, SecBlindGame.leafInputs, show (11 : Nat) ≠ 5 by decide, ↓reduceIte, List.mem_singleton] at mem
        subst inp
        have hg := guard_planted E all sk seeds g base 11 ow p tree (by decide) ho hp16 (rowCap 11 3) (by decide)
        have hgt : gTop = bgsGuardChainF h 11 ow p tree 0
            (loNodeC (h (reqPrfBgs 11 ow p tree (skSeedOf sk)))) (rowCap 11 3) := rfl
        change loNodeC (label (guardAt 11 ow p (rowCap 11 3) tree)) = gTop
        rw [hgt]; exact hg.symm
      · have hne11 : ri ≠ 11 := by omega
        simp only [f, SecBlindGame.leafInputs, hne5, hne11, ↓reduceIte, List.mem_singleton] at mem
        subst inp
        exact (nextLabel p hp hlt11).symm
    change loNodeC (h q) = loNodeC (label (ownerAt ri ow (rowDepth ri - 0) p tree))
    rw [Nat.sub_zero, ownerAt, if_pos rfl]
    exact congrArg loNodeC (publicAnswer E all sk seeds g base read known)
  | succ k ih =>
    let d := rowDepth ri - (k + 1)
    have hd : d < rowDepth ri := by dsimp [d]; omega
    have hdk : d + 1 = rowDepth ri - k := by dsimp [d]; omega
    have rightBound : 2 * p + 1 < 2 ^ (rowDepth ri - k) := by
      have hp' : p < 2 ^ d := hp
      rw [← hdk, pow_succ]; omega
    have leftBound : 2 * p < 2 ^ (rowDepth ri - k) := by omega
    have p16 : p < 16 := hp.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (show rowDepth ri - (k + 1) ≤ 4 by omega))
    have right32 : 2 * p + 1 < 32 := rightBound.trans_le
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : rowDepth ri - k ≤ 4)).trans (by decide))
    have left32 : 2 * p < 32 := by omega
    have cap := rowCap_bounds ri d hd
    let x := bgsSubtreeF h (skSeedOf sk) tree ri ow next k (2 * p)
    let y := bgsSubtreeF h (skSeedOf sk) tree ri ow next k (2 * p + 1)
    let leftEnd := bgsEdgeChainF h ri ow d (2 * p) tree 0 x (rowCap ri d)
    let rightEnd := bgsEdgeChainF h ri ow d (2 * p + 1) tree 0 y (rowCap ri d)
    have lx : x = loNodeC (label (ownerAt ri ow (d + 1) (2 * p) tree)) := by
      rw [hdk]; exact ih (2 * p) (by omega) leftBound
    have ly : y = loNodeC (label (ownerAt ri ow (d + 1) (2 * p + 1) tree)) := by
      rw [hdk]; exact ih (2 * p + 1) (by omega) rightBound
    have el := edge_planted E all sk seeds g base ri ow d (2 * p) tree hr ho hd left32 x lx (rowCap ri d) (by omega)
    have er := edge_planted E all sk seeds g base ri ow d (2 * p + 1) tree hr ho hd right32 y ly (rowCap ri d) (by omega)
    let q := reqBgsMerge ri ow d p tree leftEnd rightEnd
    let f : Frame Address := ⟨address (w0BgsMerge ri ow d p) tree, SecBlindGame.mergeInputs ri ow d p tree leftEnd rightEnd⟩
    have read : decode q = some f := decodeMerge ri ow d p hr ho hd p16 tree leftEnd rightEnd
    have known : f.Matches label := by
      intro inp mem
      simp only [f, SecBlindGame.mergeInputs, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact el.symm
      · exact er.symm
    change loNodeC (h q) = loNodeC (label (ownerAt ri ow d p tree))
    rw [ownerAt, if_neg (Nat.ne_of_lt hd)]
    exact congrArg loNodeC (publicAnswer E all sk seeds g base read known)

theorem bgsRoundRootC_planted (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E)
    (tree : BitVec 64) (k ow : Nat) (hk : k ≤ 11) (ho : ow < 256) :
    let h := seededReference E all sk seeds g base
    bgsRoundRootC h (skSeedOf sk) tree k ow =
      loNodeC (labels (lowHalf seeds) g (ownerAt (11 - k) ow 0 0 tree)) := by
  induction k generalizing ow with
  | zero =>
    simpa only [bgsRoundRootC, Nat.sub_zero, rowDepth, ↓reduceIte, Nat.sub_self] using
      bgsSubtree_planted E all sk seeds g base 11 ow tree (by decide) ho (fun _ => zeroNodeC)
        (fun _ _ h => (Nat.lt_irrefl 11 h).elim) (fun _ _ => rfl) 3 0 (by decide) (by decide)
  | succ k ih =>
    have hri : 11 - (k + 1) < 12 := by omega
    have h11 : 11 - (k + 1) + 1 = 11 - k := by omega
    have hne11 : 11 - (k + 1) ≠ 11 := by omega
    have hD : rowDepth (11 - (k + 1)) = 4 := if_neg hne11
    have hsub := bgsSubtree_planted E all sk seeds g base (11 - (k + 1)) ow tree hri ho
      (fun lf => bgsRoundRootC (seededReference E all sk seeds g base) (skSeedOf sk) tree k ((ow % 16) * 16 + lf))
      (fun i hi _ => by
        rw [h11]
        have hi16 : i < 16 := by rw [hD] at hi; exact hi
        have hch : (ow % 16) * 16 + i < 256 := by have := Nat.mod_lt ow (by decide : 0 < 16); omega
        exact ih _ (by omega) hch)
      (fun h => (hne11 h).elim) 4 0 (by rw [hD]) (by rw [hD]; decide)
    simpa only [bgsRoundRootC, hD, Nat.sub_self] using hsub

theorem bgsTopLeafC_planted (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E)
    (tree : BitVec 64) (u : Nat) (hu : u < 32) :
    let h := seededReference E all sk seeds g base
    bgsTopLeafC h (skSeedOf sk) tree u =
      loNodeC (labels (lowHalf seeds) g (topAt 5 u tree)) := by
  intro h
  have h11 : bgsRoundRootC h (skSeedOf sk) tree 11 u = bgsTopLeafC h (skSeedOf sk) tree u := rfl
  rw [← h11]
  simpa only [topAt, ↓reduceIte, Nat.sub_self] using
    bgsRoundRootC_planted E all sk seeds g base tree 11 u le_rfl (hu.trans (by decide))

theorem bgsTopNodeM_planted (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E)
    (tree : BitVec 64) (k p : Nat) (hk : k ≤ 3) (hp : p < 2 ^ (4 - k)) :
    let h := seededReference E all sk seeds g base
    bgsTopNodeM h (skSeedOf sk) tree k p =
      loNodeM (labels (lowHalf seeds) g (topAt (4 - k) p tree)) := by
  let h := seededReference E all sk seeds g base
  let label := labels (lowHalf seeds) g
  induction k generalizing p with
  | zero =>
    have hp16 : p < 16 := hp
    let x := bgsTopLeafC h (skSeedOf sk) tree (2 * p)
    let y := bgsTopLeafC h (skSeedOf sk) tree (2 * p + 1)
    let q := reqBgsTopMerge5 p tree x y
    let f : Frame Address := ⟨address (w0BgsTopMerge 5 p) tree,
      [(topAt 5 (2 * p) tree, .chain x), (topAt 5 (2 * p + 1) tree, .chain y)]⟩
    have read : decode q = some f := decodeTop5 p hp16 tree x y
    have known : f.Matches label := by
      intro a ha
      simp only [f, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact (bgsTopLeafC_planted E all sk seeds g base tree (2 * p) (by omega)).symm
      · exact (bgsTopLeafC_planted E all sk seeds g base tree (2 * p + 1) (by omega)).symm
    change loNodeM (h q) = loNodeM (label (topAt 4 p tree))
    rw [topAt, if_neg (by decide : (4 : Nat) ≠ 5), if_pos rfl]
    exact congrArg loNodeM (publicAnswer E all sk seeds g base read known)
  | succ k ih =>
    let lvl := 4 - (k + 1)
    have hlvl : lvl < 4 := by dsimp [lvl]; omega
    have hsucc : lvl + 1 = 4 - k := by dsimp [lvl]; omega
    have hne5 : lvl ≠ 5 := by omega
    have hne4 : lvl ≠ 4 := by omega
    have rightBound : 2 * p + 1 < 2 ^ (4 - k) := by
      have hp' : p < 2 ^ lvl := hp
      rw [← hsucc, pow_succ]; omega
    have leftBound : 2 * p < 2 ^ (4 - k) := by omega
    let x := bgsTopNodeM h (skSeedOf sk) tree k (2 * p)
    let y := bgsTopNodeM h (skSeedOf sk) tree k (2 * p + 1)
    let q := reqBgsTopMerge lvl p tree x y
    let f : Frame Address := ⟨address (w0BgsTopMerge lvl p) tree,
      [(topAt (lvl + 1) (2 * p) tree, .merkle x), (topAt (lvl + 1) (2 * p + 1) tree, .merkle y)]⟩
    have read : decode q = some f := decodeTop lvl p hlvl hp tree x y
    have known : f.Matches label := by
      intro a ha
      simp only [f, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [hsucc]; exact (ih (2 * p) (by omega) leftBound).symm
      · rw [hsucc]; exact (ih (2 * p + 1) (by omega) rightBound).symm
    change loNodeM (h q) = loNodeM (label (topAt lvl p tree))
    rw [topAt, if_neg hne5, if_neg hne4]
    exact congrArg loNodeM (publicAnswer E all sk seeds g base read known)

theorem bgsRoot256_planted (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E) (tree : BitVec 64) :
    let h := seededReference E all sk seeds g base
    bgsRoot256F h (skSeedOf sk) tree = labels (lowHalf seeds) g (topAt 0 0 tree) := by
  let h := seededReference E all sk seeds g base
  let label := labels (lowHalf seeds) g
  let x := bgsTopNodeM h (skSeedOf sk) tree 3 0
  let y := bgsTopNodeM h (skSeedOf sk) tree 3 1
  have lx : x = loNodeM (label (topAt 1 0 tree)) :=
    bgsTopNodeM_planted E all sk seeds g base tree 3 0 le_rfl (by decide)
  have ly : y = loNodeM (label (topAt 1 1 tree)) :=
    bgsTopNodeM_planted E all sk seeds g base tree 3 1 le_rfl (by decide)
  let f : Frame Address := ⟨address (w0BgsTopMerge 0 0) tree,
    [(topAt 1 0 tree, .merkle x), (topAt 1 1 tree, .merkle y)]⟩
  have read : decode (reqBgsTopMerge 0 0 tree x y) = some f := decodeTop 0 0 (by decide) (by decide) tree x y
  have known : f.Matches label := by
    intro inp mem
    simp only [f, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact lx.symm
    · exact ly.symm
  exact publicAnswer E all sk seeds g base read known

/-! ### Ideal interaction with explicit signing log and charged verifier queries -/

abbrev GameSpec := World + SigningSpec F5Sizes
abbrev GameLog := SigningLog F5Sizes
abbrev F5Adversary := Adversary F5Sizes
abbrev GameOutput := Option (Forgery F5Sizes) × Bool

def idealAnswer (h : Hash) (sk : SecretKey) :
    (q : GameSpec.Domain) → ProbComp (GameSpec.Range q)
  | .inl (.inl n) => query (spec := unifSpec) n
  | .inl (.inr q) => pure (h q)
  | .inr m => pure (Security.entries h .sign (sk, m)).1

def idealCost (h : Hash) (sk : SecretKey) : GameSpec.Domain → Nat
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr m => (Security.entries h .sign (sk, m)).2

def addLog (q : GameSpec.Domain) (x : GameSpec.Range q) (log : GameLog) : GameLog :=
  match q with
  | .inl _ => log
  | .inr m => ⟨m, x⟩ :: log

def addTrace (q : GameSpec.Domain) (trace : List Query) : List Query :=
  match q with
  | .inl (.inr q) => q :: trace
  | _ => trace

def idealRun {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp GameSpec α) :
    Nat → GameLog → List Query → ProbComp (α × Nat × GameLog × List Query) :=
  OracleComp.construct (fun x u log trace => pure (x, u, log, trace))
    (fun q _ tail u log trace => do
      let x ← idealAnswer h sk q
      tail x (u + idealCost h sk q) (addLog q x log) (addTrace q trace)) p

def queryTrace {α : Type} (h : Hash) (p : OracleComp HashSpec α) : List Query :=
  OracleComp.construct (fun _ => []) (fun q _ k => q :: k (h q)) p

abbrev liftHash {α : Type} (p : OracleComp HashSpec α) : OracleComp GameSpec α :=
  liftM (liftM p : OracleComp World α)

theorem idealRun_hash {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp HashSpec α)
    (u : Nat) (log : GameLog) (trace : List Query) :
    idealRun h sk (liftHash p) u log trace =
      pure (evalWithAnswerFn h p, u + hashCalls h p, log, (queryTrace h p).reverse ++ trace) := by
  induction p using OracleComp.inductionOn generalizing u trace with
  | pure a =>
    simp only [idealRun, construct_pure, evalWithAnswerFn_pure, hashCalls,
      queryTrace, Nat.add_zero, List.reverse_nil, List.nil_append]
    rfl
  | query_bind q k ih =>
    unfold liftHash
    rw [liftM_bind, liftM_bind]
    change idealRun h sk ((liftM (GameSpec.query (.inl (.inr q))) : OracleComp GameSpec _) >>=
      fun x => liftHash (k x)) u log trace = _
    simp only [idealRun, construct_query_bind, idealAnswer, pure_bind, idealCost, addLog, addTrace]
    change idealRun h sk (liftHash (k (h q))) (u + 1) log (q :: trace) = _
    rw [ih, evalWithAnswerFn_bind]
    have calls : hashCalls h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) =
        1 + hashCalls h (k (h q)) := rfl
    have traceStep : queryTrace h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) =
        q :: queryTrace h (k (h q)) := rfl
    rw [calls, traceStep, List.reverse_cons, List.append_assoc, List.singleton_append, Nat.add_assoc]
    have answer : evalWithAnswerFn h (liftM (HashSpec.query q) : OracleComp HashSpec _) = h q := rfl
    rw [answer]

open private specHandlers logging_run from ShrincsGolfCandidate.F5_2871.SecTransfer

theorem idealRun_projection {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp GameSpec α)
    (u : Nat) (log : GameLog) (trace : List Query) :
    (fun z => ((z.1, z.2.2.1.reverse), z.2.1)) <$> idealRun h sk p u log trace =
      (fun z => ((z.1.1, log.reverse ++ z.1.2), z.2)) <$>
        ((simulateQ (specHandlers h (Security.entries h) sk) p).run).run u := by
  induction p using OracleComp.inductionOn generalizing u log trace with
  | pure x => simp [idealRun, WriterT.run_pure]
  | query_bind q k ih =>
    rw [idealRun, construct_query_bind, map_bind]
    simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind, StateT.run_bind, map_bind]
    have effect :
        ((specHandlers h (Security.entries h) sk q).run).run u =
          (fun x => ((x, (addLog q x []).reverse), u + idealCost h sk q)) <$> idealAnswer h sk q := by
      rcases q with (⟨coin | q⟩ | msg)
      · change (fun z : GameSpec.Range (.inl (.inl coin)) × Nat => ((z.1, []), z.2)) <$>
          (SecTransfer.fixedRun h (World.query (.inl coin))).run u = _
        rw [show (liftM (World.query (.inl coin)) : OracleComp World _) =
            ((liftM (World.query (.inl coin)) : OracleComp World _) >>= pure) by simp]
        rw [SecTransfer.fixedRun_query]
        simp only [SecTransfer.fixedRun_pure, StateT.run_pure, ← map_eq_pure_bind, Functor.map_map]
        rfl
      · change (fun z : BitVec 256 × Nat => ((z.1, []), z.2)) <$>
          (SecTransfer.fixedRun h (World.query (.inr q))).run u = _
        rw [show (liftM (World.query (.inr q)) : OracleComp World _) =
            ((liftM (World.query (.inr q)) : OracleComp World _) >>= pure) by simp]
        rw [SecTransfer.fixedRun_query]
        simp only [SecTransfer.fixedRun_pure, StateT.run_pure]
        rfl
      · change (((QueryImpl.withLogging (spec := SigningSpec F5Sizes)
          (fun m => SecTransfer.entry (Security.entries h) .sign (sk, m)) msg).run)).run u = _
        rw [logging_run, StateT.run_map, SecTransfer.entry_run, map_pure]
        rfl
    rw [effect, bind_map_left]
    apply bind_congr; intro x
    change (fun z => ((z.1, z.2.2.1.reverse), z.2.1)) <$> idealRun h sk (k x) _ _ _ = _
    rw [ih]
    simp only [StateT.run_map, Functor.map_map]
    have append : (addLog q x log).reverse = log.reverse ++ (addLog q x []).reverse := by
      cases q <;> simp [addLog]
    simp only [append, List.append_assoc]

noncomputable def queryGame (a : F5Adversary) (pk : PublicKey) :
    OracleComp GameSpec GameOutput := do
  let f ← a pk
  let some f := f | return (none, false)
  let accepted ← liftHash (SecFinalTransfer.verifyOracle f.message pk (WireCodec.decodeSig f.signature))
  return (some f, accepted)

def Won (out : GameOutput) (log : GameLog) : Prop :=
  ∃ f, out.1 = some f ∧ out.2 = true ∧ ¬ log.Contains f.message f.signature

theorem idealRun_bind {α β : Type} (h : Hash) (sk : SecretKey) (p : OracleComp GameSpec α)
    (k : α → OracleComp GameSpec β) (u : Nat) (log : GameLog) (trace : List Query) :
    idealRun h sk (p >>= k) u log trace =
      idealRun h sk p u log trace >>= fun x => idealRun h sk (k x.1) x.2.1 x.2.2.1 x.2.2.2 := by
  induction p using OracleComp.inductionOn generalizing u log trace with
  | pure x => simp [idealRun]
  | query_bind q k' ih =>
    simp only [idealRun, bind_assoc, construct_query_bind]
    exact bind_congr fun x => ih x _ _ _

theorem idealRun_monotone {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp GameSpec α)
    (u : Nat) (log : GameLog) (trace : List Query) (out : α × Nat × GameLog × List Query)
    (run : out ∈ support (idealRun h sk p u log trace)) :
    u ≤ out.2.1 ∧ log.length ≤ out.2.2.1.length := by
  induction p using OracleComp.inductionOn generalizing u log trace with
  | pure x =>
    simp only [idealRun, construct_pure, mem_support_pure_iff] at run
    subst out; exact ⟨le_rfl, le_rfl⟩
  | query_bind q k ih =>
    simp only [idealRun, construct_query_bind, mem_support_bind_iff] at run
    obtain ⟨x, _, tail⟩ := run
    obtain ⟨hu, hl⟩ := ih x _ _ _ tail
    exact ⟨(Nat.le_add_right _ _).trans hu, Nat.le_trans (by cases q <;> simp [addLog]) hl⟩

theorem idealRun_trace_cost {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp GameSpec α)
    (u : Nat) (log : GameLog) (trace : List Query) (out : α × Nat × GameLog × List Query)
    (run : out ∈ support (idealRun h sk p u log trace)) :
    out.2.2.2.length + u ≤ out.2.1 + trace.length := by
  induction p using OracleComp.inductionOn generalizing u log trace with
  | pure x =>
    simp only [idealRun, construct_pure, mem_support_pure_iff] at run
    subst out; exact Nat.add_comm _ _ |>.le
  | query_bind q k ih =>
    simp only [idealRun, construct_query_bind, mem_support_bind_iff] at run
    obtain ⟨x, _, tail⟩ := run
    have cost := ih x _ _ _ tail
    have step : (addTrace q trace).length ≤ trace.length + idealCost h sk q := by
      rcases q with (coin | hash) | sign <;> simp [addTrace, idealCost]
    omega

def CutWin {α : Type} (P : α → GameLog → Prop) (Q : Nat)
    (out : α × Nat × GameLog × List Query) : Prop :=
  out.2.1 ≤ Q ∧ out.2.2.1.WithinLifetime ∧ P out.1 out.2.2.1

noncomputable def score (z : GameOutput × Nat × GameLog × List Query) : Bool × Nat := by
  classical
  exact (decide z.2.2.1.WithinLifetime && decide (Won z.1 z.2.2.1), z.2.1)

theorem score_event (Q : Nat) (z : GameOutput × Nat × GameLog × List Query) :
    ((score z).1 = true ∧ (score z).2 ≤ Q) ↔ CutWin Won Q z := by
  simp only [score, CutWin, Bool.and_eq_true_iff, decide_eq_true_eq]; tauto

def winningScore (r : Bool × Nat) : Bool × Nat :=
  if r.1 then r else (false, 0)

theorem score_from_spec (h : Hash) (sk : SecretKey) (a : F5Adversary) :
    winningScore <$> (SecTransfer.specGameWithKey h (Security.entries h) a sk).run 0 =
      (winningScore ∘ score) <$> idealRun h sk (queryGame a (keygenF h sk)) Spec.KEYGEN_CALLS [] [] := by
  classical
  let pk := keygenF h sk
  rw [queryGame, idealRun_bind, map_bind]
  simp only [SecTransfer.specGameWithKey, StateT.run_bind, SecTransfer.entry_run, Security.entries,
    Nat.zero_add, pure_bind, map_bind]
  have proj := idealRun_projection h sk (a pk) Spec.KEYGEN_CALLS [] []
  simp only [List.reverse_nil, List.nil_append, id_map'] at proj
  rw [← proj, bind_map_left]
  apply bind_congr
  rintro ⟨_ | f, u, log, trace⟩
  · simp only [idealRun, construct_pure, map_pure, StateT.run_pure]
    simp [winningScore, score, Won]
  · dsimp only
    rw [idealRun_bind, idealRun_hash, pure_bind]
    simp only [idealRun, construct_pure, map_pure, StateT.run_bind, StateT.run_pure,
      SecTransfer.entry_run, Security.entries, Spec.verifyWireF, Spec.verifyWireCallsF,
      SecFinalTransfer.eval_verifyOracle, pure_bind, winningScore, Function.comp_def, score, Won,
      SigningLog.Contains, List.mem_reverse]
    by_cases accept : verifyStructF h (keygenF h sk) f.message (WireCodec.decodeSig f.signature) = true
    · have hcalls := SecFinalTransfer.hashCalls_verifyOracle_of_accept h sk f.message (WireCodec.decodeSig f.signature) accept
      simp only [accept, hcalls, ↓reduceIte, Option.isSome_some, Bool.true_and,
        Option.some.injEq, exists_eq_left', true_and, SigningLog.WithinLifetime, List.length_reverse]
    · simp only [accept, ↓reduceIte, Option.isSome_none, Bool.false_and, Bool.and_false,
        Option.some.injEq, false_and, and_false, exists_false, decide_false, Bool.false_eq_true]

theorem ideal_event (h : Hash) (sk : SecretKey) (a : F5Adversary) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | (SecTransfer.specGameWithKey h (Security.entries h) a sk).run 0] =
      Pr[CutWin Won Q | idealRun h sk (queryGame a (keygenF h sk)) Spec.KEYGEN_CALLS [] []] := by
  let event (r : Bool × Nat) := r.1 = true ∧ r.2 ≤ Q
  have unchanged (r : Bool × Nat) : event (winningScore r) ↔ event r := by
    rcases r with ⟨_ | _, u⟩ <;> simp [event, winningScore]
  rw [show Pr[event | (SecTransfer.specGameWithKey h (Security.entries h) a sk).run 0] =
      Pr[event | winningScore <$> (SecTransfer.specGameWithKey h (Security.entries h) a sk).run 0] by
    rw [probEvent_map]; exact probEvent_ext (fun r _ => (unchanged r).symm)]
  rw [score_from_spec, probEvent_map]
  apply probEvent_ext; intro z _
  exact (unchanged (score z)).trans (score_event Q z)

/-! ### Uniformity of accepted `H_MSG` fields and tape-coverage budget -/

variable (tgt) in
def acceptedFiber (d : HMsgDecoded) :=
  {x : BitVec 256 // (hmsgAcceptT tgt) x = true ∧ decodeHMsg x = d}

noncomputable instance (d : HMsgDecoded) : Fintype ((acceptedFiber tgt) d) :=
  inferInstanceAs (Fintype {x : BitVec 256 // (hmsgAcceptT tgt) x = true ∧ decodeHMsg x = d})

variable (tgt) in
noncomputable def fiberEquiv (a b : HMsgDecoded) : (acceptedFiber tgt) a ≃ (acceptedFiber tgt) b := by
  apply Fintype.equivOfCardEq
  simp only [acceptedFiber, Fintype.card_subtype, card_hmsgAcceptT_fiber]

variable (tgt) in
noncomputable def swapAnswers (a b : HMsgDecoded) (ne : a ≠ b) : BitVec 256 ≃ BitVec 256 := by
  classical
  let e := (fiberEquiv tgt) a b
  let f (x : BitVec 256) : BitVec 256 :=
    if ha : (hmsgAcceptT tgt) x = true ∧ decodeHMsg x = a then (e ⟨x, ha⟩).val
    else if hb : (hmsgAcceptT tgt) x = true ∧ decodeHMsg x = b then (e.symm ⟨x, hb⟩).val
    else x
  have inv : Function.Involutive f := by
    intro x
    by_cases ha : (hmsgAcceptT tgt) x = true ∧ decodeHMsg x = a
    · let y := e ⟨x, ha⟩
      have hn : ¬ ((hmsgAcceptT tgt) y.val = true ∧ decodeHMsg y.val = a) := by
        intro h; exact ne (h.2.symm.trans y.property.2)
      change f (f x) = x; simp only [f, dif_pos ha]
      change f y.val = x; simp only [f, dif_neg hn, dif_pos y.property]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x, ha⟩)
    · by_cases hb : (hmsgAcceptT tgt) x = true ∧ decodeHMsg x = b
      · let y := e.symm ⟨x, hb⟩
        change f (f x) = x; simp only [f, dif_neg ha, dif_pos hb]
        change f y.val = x; simp only [f, dif_pos y.property]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hb⟩)
      · simp only [f, dif_neg ha, dif_neg hb]
  exact ⟨f, f, inv, inv⟩

theorem swapAnswers_accept (a b : HMsgDecoded) (ne : a ≠ b) (x : BitVec 256) :
    (hmsgAcceptT tgt) ((swapAnswers tgt) a b ne x) = (hmsgAcceptT tgt) x := by
  classical
  unfold swapAnswers; dsimp only [Equiv.coe_fn_mk]
  split
  next hx => exact (((fiberEquiv tgt) a b ⟨x, hx⟩).property.1).trans hx.1.symm
  next =>
    split
    next hx => exact (((fiberEquiv tgt) a b).symm ⟨x, hx⟩).property.1.trans hx.1.symm
    next => rfl

theorem swapAnswers_decode (a b : HMsgDecoded) (ne : a ≠ b) (x : BitVec 256)
    (ok : (hmsgAcceptT tgt) x = true) :
    decodeHMsg ((swapAnswers tgt) a b ne x) = Equiv.swap a b (decodeHMsg x) := by
  classical
  unfold swapAnswers; dsimp only [Equiv.coe_fn_mk]
  split
  next hx => rw [((fiberEquiv tgt) a b ⟨x, hx⟩).property.2, hx.2, Equiv.swap_apply_left]
  next ha =>
    split
    next hx => rw [(((fiberEquiv tgt) a b).symm ⟨x, hx⟩).property.2, hx.2, Equiv.swap_apply_right]
    next hb => exact (Equiv.swap_apply_of_ne_of_ne (fun h => ha ⟨ok, h⟩) (fun h => hb ⟨ok, h⟩)).symm

variable (tgt) in
def completedField (r : Row) (fallback : HMsgDecoded) : HMsgDecoded :=
  ((SecAdvance.stop tgt) r).elim fallback (fun c => decodeHMsg (r.2 (Fin.ofNat _ c)))

def transformRow (f : BitVec 256 ≃ BitVec 256) : Row ≃ Row where
  toFun r := (r.1, f ∘ r.2)
  invFun r := (r.1, f.symm ∘ r.2)
  left_inv r := by simp [Function.comp_def]
  right_inv r := by simp [Function.comp_def]

theorem swap_completedField (a b : HMsgDecoded) (ne : a ≠ b) (r : Row) (d : HMsgDecoded) :
    (completedField tgt) (transformRow ((swapAnswers tgt) a b ne) r) (Equiv.swap a b d) =
      Equiv.swap a b ((completedField tgt) r d) := by
  classical
  have same : (SecAdvance.stop tgt) (transformRow ((swapAnswers tgt) a b ne) r) = (SecAdvance.stop tgt) r := by
    unfold SecAdvance.stop; congr 1; funext c; exact swapAnswers_accept a b ne _
  unfold completedField; rw [same]
  cases hs : (SecAdvance.stop tgt) r with
  | none => rfl
  | some c =>
    apply swapAnswers_decode
    exact (Extraction.findCtrAux_some _ _ _ _ hs).2.2.1

theorem completedField_uniform :
    𝒮[(fun p : Row × HMsgDecoded => (completedField tgt) p.1 p.2) <$> ($ᵗ (Row × HMsgDecoded))] =
      𝒮[$ᵗ HMsgDecoded] := by
  classical
  let sample := (fun p : Row × HMsgDecoded => (completedField tgt) p.1 p.2) <$> ($ᵗ (Row × HMsgDecoded))
  have constant (a b : HMsgDecoded) : Pr[= a | sample] = Pr[= b | sample] := by
    by_cases same : a = b
    · rw [same]
    let e := Equiv.prodCongr (transformRow ((swapAnswers tgt) a b same)) (Equiv.swap a b)
    have uniform : 𝒮[e <$> ($ᵗ (Row × HMsgDecoded))] = 𝒮[$ᵗ (Row × HMsgDecoded)] :=
      evalSPMF_map_bijective_uniform_cross _ e e.bijective
    rw [show Pr[= a | sample] = Pr[= a | (fun p : Row × HMsgDecoded => (completedField tgt) p.1 p.2) <$>
        (e <$> ($ᵗ (Row × HMsgDecoded)))] by
      simp only [sample, probOutput_def, evalSPMF_map, uniform]]
    unfold sample
    rw [probOutput_map, probOutput_map, probEvent_map]
    apply probEvent_ext; rintro ⟨r, d⟩ _
    change (completedField tgt) (transformRow ((swapAnswers tgt) a b same) r) (Equiv.swap a b d) = a ↔
      (completedField tgt) r d = b
    rw [swap_completedField]
    constructor
    · intro h; exact (Equiv.swap a b).injective (h.trans (Equiv.swap_apply_right a b).symm)
    · intro h; exact (congrArg (Equiv.swap a b) h).trans (Equiv.swap_apply_right a b)
  apply evalSPMF_ext; intro a
  change Pr[= a | sample] = _
  have sum : ∑' x : HMsgDecoded, Pr[= x | sample] = 1 := by simp
  simp_rw [constant _ a] at sum
  rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at sum
  rw [probOutput_uniformSample]
  have hn : (Fintype.card HMsgDecoded : ENNReal) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr; let : Nonempty HMsgDecoded := ⟨a⟩; exact Fintype.card_ne_zero
  have ht : (Fintype.card HMsgDecoded : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc
    Pr[= a | sample] = (Fintype.card HMsgDecoded : ENNReal)⁻¹ *
        ((Fintype.card HMsgDecoded : ENNReal) * Pr[= a | sample]) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hn ht, one_mul]
    _ = _ := by rw [sum, mul_one]

def sampleList {α : Type} (p : ProbComp α) : Nat → ProbComp (List α)
  | 0 => pure []
  | n + 1 => do
    let x ← p
    let xs ← sampleList p n
    pure (x :: xs)

theorem sampleList_map {α β : Type} (f : α → β) (p : ProbComp α) (q : ProbComp β)
    (step : 𝒮[f <$> p] = 𝒮[q]) (n : Nat) :
    𝒮[List.map f <$> sampleList p n] = 𝒮[sampleList q n] := by
  induction n with
  | zero => simp [sampleList]
  | succ n ih =>
    have he : List.map f <$> sampleList p (n + 1) =
        (f <$> p) >>= fun a => List.cons a <$> (List.map f <$> sampleList p n) := by
      simp only [sampleList, map_eq_pure_bind, bind_assoc, pure_bind, List.map_cons]
    rw [he, evalSPMF_bind, step]
    simp only [sampleList, evalSPMF_bind, ← map_eq_pure_bind, evalSPMF_map, ih]

def consEquiv (n : Nat) (α : Type) : α × (Fin n → α) ≃ (Fin (n + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv p := by simp
  right_inv f := by funext j; cases j using Fin.cases <;> rfl

theorem uniformList {α : Type} [Fintype α] [SampleableType α] (n : Nat) :
    𝒮[sampleList ($ᵗ α) n] = 𝒮[List.ofFn <$> ($ᵗ (Fin n → α))] := by
  induction n with
  | zero =>
    simp only [sampleList]
    have h : (List.ofFn : (Fin 0 → α) → List α) = fun _ => [] := by funext f; exact List.ofFn_zero
    rw [h]; apply evalSPMF_ext_iff.mpr; intro xs; rw [probOutput_map]
    by_cases he : [] = xs <;> simp [he, Ne.symm]
  | succ n ih =>
    have hu := evalSPMF_map_bijective_uniform_cross _ (consEquiv n α) (consEquiv n α).bijective
    rw [evalSPMF_map, ← hu, ← evalSPMF_map, Functor.map_map]
    rw [evalSPMF_map, Circuit.uniform_product]
    simp only [sampleList, evalSPMF_bind, evalSPMF_pure, map_bind, map_pure]
    apply bind_congr; intro a
    have ih' := congrArg (fun law => List.cons a <$> law) ih
    simp only [evalSPMF_map, Functor.map_map] at ih'
    convert ih' using 1
    · rw [← evalSPMF_map, map_eq_pure_bind]; simp
    · simp [consEquiv, List.ofFn_succ]

variable (tgt) in
def acceptedField (r : Row) : Option HMsgDecoded :=
  ((SecAdvance.stop tgt) r).map (fun c => decodeHMsg (r.2 (Fin.ofNat _ c)))

variable (tgt) in
def signingHistory : List Row → List HMsgDecoded := List.filterMap (acceptedField tgt)

theorem history_subset (t : List (Row × HMsgDecoded)) :
    (signingHistory tgt) (t.map Prod.fst) ⊆ t.map (fun p => (completedField tgt) p.1 p.2) := by
  intro d mem
  obtain ⟨r, hr, fields⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨r', fallback⟩, ht, eq⟩ := List.mem_map.mp hr
  change r' = r at eq; subst r'
  refine List.mem_map.mpr ⟨(r, fallback), ht, ?_⟩
  cases hs : (SecAdvance.stop tgt) r with
  | none => simp [acceptedField, hs] at fields
  | some c => simpa [completedField, acceptedField, hs] using fields

open private expectedValue_map from ShrincsGolfCandidate.F5_2871.BlindCore in
theorem tapeCoverage (cov : (SecCoverage.CoverageBound tgt)) (n : Nat) (hn : n ≤ LIFETIME) :
    expectedValue (SecAdvance.sample n) ((SecCoverage.density tgt) ∘ (signingHistory tgt)) ≤ Rates.rLo := by
  let tape := sampleList ($ᵗ (Row × HMsgDecoded)) n
  have rowLaw : 𝒮[(Prod.fst : Row × HMsgDecoded → Row) <$> ($ᵗ (Row × HMsgDecoded))] =
      𝒮[SecAdvance.draw] := by
    rw [evalSPMF_map_fst_uniformSample_prod, Circuit.uniform_product]; rfl
  have bare : 𝒮[List.map Prod.fst <$> tape] = 𝒮[SecAdvance.sample n] := by
    have eq (k : Nat) : sampleList SecAdvance.draw k = SecAdvance.sample k := by
      induction k with
      | zero => rfl
      | succ k ih => simp only [sampleList, SecAdvance.sample, ih]
    rw [← eq]; exact sampleList_map _ _ _ rowLaw n
  have fields : 𝒮[List.map (fun p : Row × HMsgDecoded => (completedField tgt) p.1 p.2) <$> tape] =
      𝒮[List.ofFn <$> ($ᵗ (Fin n → HMsgDecoded))] :=
    (sampleList_map _ _ _ completedField_uniform n).trans (uniformList n)
  have swapMean {α : Type} (p q : ProbComp α) (eq : 𝒮[p] = 𝒮[q]) (f : α → ENNReal) :
      expectedValue p f = expectedValue q f := by
    simp only [expectedValue, probOutput_def, eq]
  rw [← swapMean _ _ bare, expectedValue_map]
  refine (expectedValue_mono _ (fun rows => SecCoverage.density_mono (history_subset rows))).trans ?_
  rw [← expectedValue_map, swapMean _ _ fields]
  exact SecCoverage.mean_density cov n hn

theorem tapeCoverage_budget (cov : (SecCoverage.CoverageBound tgt)) {α : Type} (n Q : Nat) (hn : n ≤ LIFETIME)
    (run : List Row → ProbComp α) (covered : α → Prop)
    (charge : ∀ t, Pr[covered | run t] ≤
      (Q : ENNReal) * (SecCoverage.density tgt) ((signingHistory tgt) t)) :
    Pr[covered | SecAdvance.sample n >>= run] ≤ (Q : ENNReal) * Rates.rLo := by
  rw [probEvent_bind_eq_expectedValue]
  refine (expectedValue_mono _ charge).trans ?_
  have factor :
      expectedValue (SecAdvance.sample n) (fun t => (Q : ENNReal) *
        (SecCoverage.density tgt) ((signingHistory tgt) t)) =
      (Q : ENNReal) *
        expectedValue (SecAdvance.sample n) (fun t => (SecCoverage.density tgt) ((signingHistory tgt) t)) := by
    simp only [expectedValue, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun t => mul_left_comm _ _ _
  rw [factor]
  exact mul_le_mul' le_rfl (tapeCoverage cov n hn)

theorem adaptiveTapeCoverage (cov : (SecCoverage.CoverageBound tgt)) {α : Type} (n Q : Nat) (hn : n ≤ LIFETIME)
    (program : List Row → OracleComp SecAdvance.TapeSpec α)
    (bounded : ∀ t z, z ∈ support ((SecCoverage.observe tgt) ((signingHistory tgt) t) (program t)
      (SecAdvance.initial, t)) → z.calls.length ≤ Q) :
    Pr[fun z => z.hit = true | SecAdvance.sample n >>= fun t =>
      (SecCoverage.observe tgt) ((signingHistory tgt) t) (program t) (SecAdvance.initial, t)] ≤
      (Q : ENNReal) * Rates.rLo := by
  apply tapeCoverage_budget cov n Q hn
  intro t
  let history := (signingHistory tgt) t
  have sum_le (qs : List Query) :
      (qs.map ((SecCoverage.rate tgt) history)).sum ≤ (qs.length : ENNReal) * (SecCoverage.density tgt) history := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      have step : (SecCoverage.rate tgt) history q ≤ (SecCoverage.density tgt) history := by
        unfold SecCoverage.rate; split <;> simp
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
      rw [add_comm ((qs.length : ENNReal) * (SecCoverage.density tgt) history)]
      exact add_le_add step ih
  refine (SecCoverage.coverage_charge history (program t) _).trans ?_
  refine (expectedValue_mono_of_support (fun z hz => (sum_le z.calls).trans ?_)).trans_eq
    (SecCoverage.mean_const _ _)
  exact mul_le_mul' (by exact_mod_cast bounded t z hz) le_rfl

variable (tgt) in
def CoveredAnswer (history : List HMsgDecoded) (ans : BitVec 256) : Prop :=
  (hmsgAcceptT tgt) ans = true ∧ BgsCover.bgsCoveredList history (decodeHMsg ans)

variable (tgt) in
def CertifiedDigestCache (history : List HMsgDecoded) (s : SecAdvance.State) : Prop :=
  ∀ q y, s.cache q = some y → (CoveredAnswer tgt) history y →
    ∃ m row, s.signed m = some row ∧ ∃ c, (Active tgt) row c ∧ digestQuery m row c = q

theorem initial_certified (history : List HMsgDecoded) :
    (CertifiedDigestCache tgt) history SecAdvance.initial := by
  intro q y cached _; simp [SecAdvance.initial] at cached

theorem install_certified (history : List HMsgDecoded) (s : SecAdvance.State)
    (ok : (CertifiedDigestCache tgt) history s) (m : Message) (r : Row) (fresh : s.signed m = none) :
    (CertifiedDigestCache tgt) history ((SecAdvance.install tgt) s m r) := by
  intro q y cached covered
  rw [install_cache] at cached
  cases h : (programmedAnswer tgt) m r q with
  | none =>
    rw [h, Option.none_or] at cached
    obtain ⟨msg, row, assigned, c, active, addr⟩ := ok q y cached covered
    have ne : msg ≠ m := by rintro rfl; rw [fresh] at assigned; cases assigned
    exact ⟨msg, row, by simpa only [SecAdvance.install, Function.update_of_ne ne] using assigned,
      c, active, addr⟩
  | some w =>
    unfold programmedAnswer at h
    split at h
    next hit =>
      obtain ⟨c, active, addr⟩ := hit
      exact ⟨m, r, Function.update_self _ _ _, c, active, addr⟩
    next => cases h

theorem raw_certified (history : List HMsgDecoded) (s : SecAdvance.State)
    (ok : (CertifiedDigestCache tgt) history s) (q : Query) (out : BitVec 256 × SecAdvance.State)
    (run : out ∈ support (SecAdvance.raw q s))
    (clear : s.cache q = none → ¬ (CoveredAnswer tgt) history out.1) : (CertifiedDigestCache tgt) history out.2 := by
  rw [SecAdvance.raw, support_map] at run
  obtain ⟨⟨y, c⟩, hc, rfl⟩ := run
  rw [randomOracle.run_eq] at hc
  cases hq : s.cache q with
  | some x =>
    simp only [hq, mem_support_pure_iff, Prod.mk.injEq] at hc
    obtain ⟨_, rfl⟩ := hc; exact ok
  | none =>
    simp only [hq, mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at hc
    obtain ⟨_, _, rfl, rfl⟩ := hc
    intro p z cached covered
    by_cases eq : p = q
    · subst p
      change s.cache.cacheQuery q y q = some z at cached
      rw [QueryCache.cacheQuery_self, Option.some.injEq] at cached
      subst z; exact (clear hq covered).elim
    · change s.cache.cacheQuery q y p = some z at cached
      rw [QueryCache.cacheQuery_of_ne _ _ eq] at cached
      exact ok p z cached covered

theorem terminal_clear (base : Hash) (sk : SecretKey) (msg : Message)
    (wire : Bytes SIG_BYTES) (s : Sig) (rep : WireCodec.encodeSig s = wire) (log : GameLog)
    (state : SecAdvance.State) (history : List HMsgDecoded)
    (coherent : (SecAdvance.Coherent (gcTgtF base (skSeedOf sk))) state)
    (certified : (CertifiedDigestCache (gcTgtF base (skSeedOf sk))) history state)
    (accept : verifyStructF (signedHash base sk state) (keygenF (signedHash base sk state) sk) msg s = true)
    (audit : Extraction.VerificationAudit (signedHash base sk state) sk msg s) (gc : GcCleared s)
    (exposure : let h := signedHash base sk state
      Extraction.BgsExposureAudit h (skSeedOf sk) history (Extraction.decipher h msg s) s)
    (fresh : ¬ log.Contains msg wire)
    (logged : ∀ e ∈ log, e.2 = (signStructF (signedHash base sk state) sk e.1).map WireCodec.encodeSig)
    (attempt : ∀ m r, state.signed m = some r → ∃ e ∈ log, e.1 = m)
    (cached : let q := reqHMsgFolded s.salt msg
      state.cache q = some ((signedHash base sk state) q)) : False := by
  let h := signedHash base sk state
  let q := reqHMsgFolded s.salt msg
  have keyed : (hmsgAcceptT (gcTgtF base (skSeedOf sk))) (h q) = true := by
    have k := Extraction.gc_accepted_of_audit h sk msg s accept audit gc
    rw [show gcTgtF h (skSeedOf sk) = gcTgtF base (skSeedOf sk) from gcTgtF_signedHash base sk state] at k
    exact k
  have covered : (CoveredAnswer (gcTgtF base (skSeedOf sk))) history (h q) :=
    ⟨keyed, Extraction.bgs_covered_of_exposures _ _ _ _ _ exposure⟩
  obtain ⟨m, row, assigned, c, active, addr⟩ := certified q (h q) cached covered
  obtain ⟨e, mem, hm⟩ := attempt m row assigned
  apply fresh_hmsg_unprogrammed h sk msg wire s rep log accept audit gc fresh logged
  refine ⟨e, mem, c.val, ?_⟩
  rw [hm]; dsimp only [h]
  rw [signedHash_prf base sk state m row assigned, gcTgtF_signedHash base sk state]
  refine ⟨⟨c.isLt, ?_⟩, addr⟩
  rw [signedHash_stop base sk state coherent m row assigned]
  exact active

/-! ### Disjointness of digest region and seeded circuit; `plantedRun` law -/

theorem outsideDigest_of_tag (sk : SecretKey) (q : Query) (ne3 : tagOf q ≠ 3)
    (ne2 : tagOf q ≠ 2) : ¬ DigestRegion sk q := by
  rintro (tag | ⟨msg, rfl⟩)
  · exact ne3 tag
  · exact ne2 (tagOf_reqPrfMsg _ _)

theorem mix_overlay {D : Type} (sk : SecretKey) (E : Finset Query) (C : Circuit D E)
    (words : Words D) (base digest : Words E)
    (disjoint : ∀ i q, C.request words i = some q → ¬ DigestRegion sk q.val) :
    C.overlay words (mixTables sk E base digest) = mixTables sk E (C.overlay words base) digest := by
  classical
  funext q
  by_cases hit : ∃ i, C.request words i = some q
  · obtain ⟨i, h⟩ := hit
    rw [mixTables, if_neg (disjoint i q h), C.overlay_at h, C.overlay_at h]
  · have off (i : D) : C.request words i ≠ some q := fun h => hit ⟨i, h⟩
    rw [C.overlay_off off, mixTables, mixTables, C.overlay_off off]

theorem publicReference_mix (sk : SecretKey) (E : Finset Query)
    (low : BlindCore.Table Address) (high : SecBlindGame.HighTable Address) (base digest : Words E) :
    SecBlindGame.reference decode low high (SecTransfer.extend E ∅ (mixTables sk E base digest)) =
      digestHash sk (SecBlindGame.reference decode low high (SecTransfer.extend E ∅ base))
        (SecTransfer.extend E ∅ digest) := by
  classical
  funext q
  by_cases region : DigestRegion sk q
  · have tag : tagOf q ≠ 0 := by
      rintro atZero
      rcases region with h | ⟨msg, rfl⟩
      · rw [atZero] at h; cases h
      · rw [tagOf_reqPrfMsg] at atZero; cases atZero
    have no : decode q = none := by
      cases h : decode q with
      | none => rfl
      | some f => exact (tag (decoded_public h).1).elim
    simp only [digestHash, if_pos region, SecBlindGame.reference, no]
    by_cases mem : q ∈ E
    · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_pos mem,
        mixTables, if_pos region]
    · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_neg mem]
  · have same : SecTransfer.extend E ∅ (mixTables sk E base digest) q = SecTransfer.extend E ∅ base q := by
      by_cases mem : q ∈ E
      · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_pos mem,
          mixTables, if_neg region]
      · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_neg mem]
    simp only [digestHash, if_neg region, SecBlindGame.reference, same]

theorem seededReference_mix (sk : SecretKey) (E : Finset Query) (all : structuredQueries ⊆ E)
    (seeds : Words Address) (g : Words Address) (base digest : Words E) :
    seededReference E all sk seeds g (mixTables sk E base digest) =
      digestHash sk (seededReference E all sk seeds g base) (SecTransfer.extend E ∅ digest) := by
  unfold seededReference
  rw [mix_overlay sk E (seedCircuit E all sk) seeds base digest, publicReference_mix]
  intro i q read
  have t := (seedCircuit_request E all sk seeds read).2
  apply outsideDigest_of_tag sk q.val <;> rw [t] <;> decide

theorem mixed_keygen (sk : SecretKey) (E : Finset Query) (all : structuredQueries ⊆ E)
    (seeds rows : Words Address) (ordinary digest : Words E) :
    keygenF (digestHash sk (seededReference E all sk seeds rows ordinary)
      (SecTransfer.extend E ∅ digest)) sk =
      packNode16 (merkleWords (labels (lowHalf seeds) rows keygenRoot)) := by
  rw [← seededReference_mix]
  exact keygen_planted E all sk seeds rows _

theorem seededReference_outside_seed (sk : SecretKey) (E : Finset Query)
    (all : structuredQueries ⊆ E) (seeds rows : Words Address) (base : Words E)
    (q : Query) (safe : ¬ Security.SeedRequest sk q) :
    seededReference E all sk seeds rows base q =
      SecBlindGame.reference decode (labels (lowHalf seeds) rows) (highHalf rows)
        (SecTransfer.extend E ∅ base) q := by
  have residual : SecTransfer.extend E ∅ ((seedCircuit E all sk).overlay seeds base) q =
      SecTransfer.extend E ∅ base q := by
    by_cases hq : q ∈ E
    · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_pos hq]
      apply Circuit.overlay_off
      intro i hit
      obtain ⟨wire, tag⟩ := seedCircuit_request E all sk seeds hit
      apply safe
      refine ⟨tag, ?_⟩
      have eq : seedWire sk i = q := wire
      rw [← eq]
      exact queryNode_qBlock1_2 _ _ _ (0#64, 0#64) (0#64, 0#64)
    · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_neg hq]
  simp only [seededReference, SecBlindGame.reference, residual]

theorem seededMixed_law {α : Type} (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (run : Hash → ProbComp α) :
    𝒮[($ᵗ Words E) >>= fun base => run (SecTransfer.extend E ∅ base)] =
      𝒮[(do
        let seeds ← $ᵗ Words Address
        let rows ← $ᵗ Words Address
        let ordinary ← $ᵗ Words E
        let digest ← $ᵗ Words E
        run (digestHash sk (seededReference E all sk seeds rows ordinary) (SecTransfer.extend E ∅ digest)))] := by
  rw [seedPlanting E all sk run]
  apply evalSPMF_bind_congr' _; intro seeds
  apply evalSPMF_bind_congr' _; intro rows
  have law := (mixTables_uniform sk E (fun base => run (seededReference E all sk seeds rows base))).symm
  simp_rw [seededReference_mix] at law
  exact law

noncomputable def interactionFootprint {α : Type} (p : OracleComp GameSpec α) :
    Finset Query := by
  classical
  exact OracleComp.construct (fun _ => ∅) (fun q _ tail =>
    match q with
    | .inl (.inl _) => Finset.univ.biUnion tail
    | .inl (.inr r) => insert r (Finset.univ.biUnion tail)
    | .inr _ => Finset.univ.biUnion tail) p

set_option backward.isDefEq.respectTransparency true in
def QueryCover {α : Type} (E : Finset Query) (p : OracleComp GameSpec α) : Prop :=
  OracleComp.construct (fun _ => True) (fun q _ tail =>
    (match q with | .inl (.inr r) => r ∈ E | _ => True) ∧ ∀ x, tail x) p

theorem queryCover_of_footprint {α : Type} (p : OracleComp GameSpec α)
    (E : Finset Query) (covers : interactionFootprint p ⊆ E) : QueryCover E p := by
  classical
  induction p using OracleComp.inductionOn with
  | pure x => trivial
  | query_bind q k ih =>
    simp only [QueryCover, construct_query_bind]
    simp only [interactionFootprint, construct_query_bind] at covers
    rcases q with (⟨coin | r⟩ | msg)
    · exact ⟨trivial, fun x => ih x fun _ mem =>
        covers (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, mem⟩)⟩
    · refine ⟨?_, ?_⟩
      · apply @covers r; rw [Finset.mem_insert]; exact Or.inl rfl
      · intro x; apply ih x; intro q mem; apply @covers q
        rw [Finset.mem_insert, Finset.mem_biUnion]; exact Or.inr ⟨x, Finset.mem_univ x, mem⟩
    · exact ⟨trivial, fun x => ih x fun _ mem =>
        covers (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, mem⟩)⟩

noncomputable def gameFootprint (a : F5Adversary) : Finset Query := by
  classical
  exact Finset.univ.biUnion fun pk => interactionFootprint (queryGame a pk)

set_option backward.isDefEq.respectTransparency true in
theorem game_covers (a : F5Adversary) (E : Finset Query) (pk : PublicKey)
    (covers : gameFootprint a ⊆ E) : QueryCover E (queryGame a pk) := by
  classical
  apply queryCover_of_footprint
  intro q hq; apply @covers q
  rw [gameFootprint, Finset.mem_biUnion]
  exact ⟨pk, Finset.mem_univ pk, hq⟩

noncomputable def addedQueries (a : F5Adversary) (residual : Finset Query) : Finset Query :=
  (structuredQueries ∪ gameFootprint a) ∪ residual

noncomputable def commonQueries (layout : Layout) (image : Program → Riscv.Image)
    (a : F5Adversary) (residual : Finset Query) : Finset Query :=
  SecTransfer.footprint (SecTransfer.count ((f5Sub layout image).game a) 0) ∪ addedQueries a residual

theorem structured_in_common (layout : Layout) (image : Program → Riscv.Image)
    (a : F5Adversary) (residual : Finset Query) :
    structuredQueries ⊆ commonQueries layout image a residual :=
  Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_right)

theorem game_in_common (layout : Layout) (image : Program → Riscv.Image)
    (a : F5Adversary) (residual : Finset Query) (pk : PublicKey) :
    QueryCover (commonQueries layout image a residual) (queryGame a pk) :=
  game_covers a _ pk (Finset.subset_union_right.trans
    (Finset.subset_union_left.trans Finset.subset_union_right))

theorem residual_in_common (layout : Layout) (image : Program → Riscv.Image)
    (a : F5Adversary) (residual : Finset Query) :
    residual ⊆ commonQueries layout image a residual :=
  Finset.subset_union_right.trans Finset.subset_union_right

noncomputable def plantedRun (layout : Layout) (image : Program → Riscv.Image)
    (a : F5Adversary) (residual : Finset Query) :
    ProbComp (GameOutput × Nat × GameLog × List Query) := do
  let E := commonQueries layout image a residual
  let sk ← $ᵗ SecretKey
  let seeds ← $ᵗ Words Address
  let rows ← $ᵗ Words Address
  let ordinary ← $ᵗ Words E
  let digest ← $ᵗ Words E
  let h := digestHash sk
    (seededReference E (structured_in_common layout image a residual) sk seeds rows ordinary)
    (SecTransfer.extend E ∅ digest)
  idealRun h sk (queryGame a (keygenF h sk)) KEYGEN_CALLS [] []

theorem plantedLabels_law {α : Type}
    (run : BlindCore.Table Address → SecBlindGame.HighTable Address → ProbComp α) :
    𝒮[(do let seeds ← $ᵗ Words Address
          let rows ← $ᵗ Words Address
          run (labels (lowHalf seeds) rows) (highHalf rows))] =
      𝒮[($ᵗ BlindCore.Table Address) >>= fun g => run g (fun _ => 0)] := by
  calc
    _ = 𝒮[(do
      let s ← $ᵗ BlindCore.Table Address
      let g ← $ᵗ BlindCore.Table Address
      run (fun d => if seedTag d then s d else g d) (fun _ => 0))] := by
      simp only [evalSPMF_bind]; rfl
    _ = _ := by
      have swap (s g : BlindCore.Table Address) :
          (fun d => if !seedTag d then g d else s d) =
          (fun d => if seedTag d then s d else g d) := by
        funext d; cases seedTag d <;> simp
      have law := mix_uniform (fun d => !seedTag d) (fun g => run g (fun _ => 0))
      simp_rw [swap] at law
      exact law

open private tableDraw from ShrincsGolfCandidate.F5_2871.SecTransfer in
theorem idealExperiment_planted (layout : Layout) (image : Program → Riscv.Image)
    (a : F5Adversary) (residual : Finset Query) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q |
      SecTransfer.idealExperiment (f5Sub layout image) Security.entries a (addedQueries a residual)] =
      Pr[CutWin Won Q | plantedRun layout image a residual] := by
  let E := commonQueries layout image a residual
  let run (sk : SecretKey) (h : Hash) :=
    (SecTransfer.specGameWithKey h (Security.entries h) a sk).run 0
  let H (sk : SecretKey) (seeds rows : Words Address) (ordinary digest : Words E) :=
    digestHash sk (seededReference E (structured_in_common layout image a residual) sk seeds rows ordinary)
      (SecTransfer.extend E ∅ digest)
  let fixed := do
    let sk ← $ᵗ SecretKey
    let seeds ← $ᵗ Words Address
    let rows ← $ᵗ Words Address
    let ordinary ← $ᵗ Words E
    let digest ← $ᵗ Words E
    run sk (H sk seeds rows ordinary digest)
  have law : 𝒮[SecTransfer.idealExperiment (f5Sub layout image) Security.entries a (addedQueries a residual)]
      = 𝒮[fixed] := by
    unfold SecTransfer.idealExperiment
    simp only [SecTransfer.specGame_run_key, tableDraw]
    change 𝒮[(($ᵗ Words E) >>= fun base => ($ᵗ SecretKey) >>= fun sk =>
      run sk (SecTransfer.extend E ∅ base))] = _
    rw [evalSPMF_bind_bind_swap]
    exact evalSPMF_bind_congr' _ fun sk =>
      seededMixed_law E (structured_in_common layout image a residual) sk (run sk)
  rw [← probEvent_evalSPMF, law, probEvent_evalSPMF]
  unfold fixed plantedRun
  simp only [probEvent_bind_eq_expectedValue]
  apply expectedValue_congr_of_support; intro sk _
  apply expectedValue_congr_of_support; intro seeds _
  apply expectedValue_congr_of_support; intro rows _
  apply expectedValue_congr_of_support; intro ordinary _
  apply expectedValue_congr_of_support; intro digest _
  exact ideal_event (H sk seeds rows ordinary digest) sk a Q

end ShrincsGolfCandidate.F5_2871.SecFinish
