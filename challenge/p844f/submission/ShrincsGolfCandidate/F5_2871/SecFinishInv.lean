import ShrincsGolfCandidate.F5_2871.SecFinishTail

/-!
# F5_2871 Blind-Game Exposure Invariants & Logged Signing Attempts

Proves `ExposureInvariant seen := PairedExposed seen ∧ BgsTopAllOrNone (seen · ≠ none) ∧
WotsAnchorClosed (seen · ≠ none)` unconditionally across `blindGame`, completely eliminating
the need for a BGS `AnchorClosed` / `SecFinishExp` module.
-/

namespace ShrincsGolfCandidate.F5_2871.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec Wire SecCodec BgsCode Digits
open SecAdvance (Row Active digestQuery install_cache programmedAnswer)
open SecPlantedTransfer Extraction BgsCover
open SecBlindGame (Address Frame address guardAt ownerAt edgeAt topAt chainAt xmssAt queryTree
  wideOutput)
open SecPlanting (Circuit Words structuredQueries)
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512
set_option linter.constructorNameAsVariable false

-- gate target of the signer's walk (fixed by the key and the tree answers)
variable {tgt : Nat → Nat}
set_option linter.unusedSectionVars false

/-! ### Composite Exposure Invariant -/

def ExposureInvariant (seen : BlindCore.Record Address) : Prop :=
  PairedExposed seen ∧
    BgsTopAllOrNone (fun a => seen a ≠ none) ∧
    WotsAnchorClosed (fun a => seen a ≠ none)

def PairedSites (sites : List Address) : Prop :=
  ∀ q f, decode q = some f → wideOutput q = false →
    ∀ a ∈ f.inputs, ∀ b ∈ f.inputs, a.1 ∈ sites ↔ b.1 ∈ sites

theorem head_mem {α : Type} {xs : List α} {x : α} (head : xs.head? = some x) :
    x ∈ xs := by
  cases xs with
  | nil => cases head
  | cons first rest =>
    have eq : first = x := Option.some.inj head
    subst x; exact List.mem_cons_self ..

theorem ExposureInvariant.congr {seen next : BlindCore.Record Address}
    (inv : ExposureInvariant seen) (same : ∀ a, next a = none ↔ seen a = none) :
    ExposureInvariant next := by
  refine ⟨?_, ?_, ?_⟩
  · intro q f frame narrow a ha b hb
    rw [same, same]
    exact inv.1 q f frame narrow a ha b hb
  · intro tree a ha hint lvl hl p hp
    have hold : seen a ≠ none := fun h => ha ((same a).mpr h)
    exact fun h => inv.2.1 tree a hold hint lvl hl p hp ((same _).mp h)
  · intro q f a frame head needed seenInput
    exact fun missing => inv.2.2 q f a frame head needed
      (fun missingInput => seenInput ((same a.1).mpr missingInput)) ((same f.site).mp missing)

theorem exposeSites_present (sites : List Address) (seen next : BlindCore.Record Address)
    (run : next ∈ support (exposeSites sites seen)) (a : Address) :
    next a ≠ none ↔ a ∈ sites ∨ seen a ≠ none := by
  induction sites generalizing seen with
  | nil =>
    simp only [exposeSites, mem_support_pure_iff] at run
    subst next; simp
  | cons site sites ih =>
    simp only [exposeSites, mem_support_bind_iff] at run
    obtain ⟨label, _, rest⟩ := run
    rw [ih _ rest, List.mem_cons]
    by_cases same : a = site
    · subst site; simp
    · simp [same]

theorem ExposureInvariant.expose {sites : List Address}
    {seen next : BlindCore.Record Address} (inv : ExposureInvariant seen)
    (run : next ∈ support (exposeSites sites seen))
    (paired : PairedSites sites)
    (bgsTop : BgsTopAllOrNone (fun a => a ∈ sites))
    (wotsClosed : WotsAnchorClosed (fun a => a ∈ sites)) :
    ExposureInvariant next := by
  let g : BlindCore.Table Address := fun _ => 0
  refine (show ExposureInvariant (installLabels g sites seen) from
    ⟨installLabels_paired g sites seen inv.1 paired,
      bgsTopAllOrNone_install g sites seen inv.2.1 bgsTop,
      wotsAnchorClosed_install g sites seen inv.2.2 wotsClosed⟩).congr ?_
  intro a
  have present := exposeSites_present sites seen next run a
  by_cases mem : a ∈ sites
  · simp only [installLabels, if_pos mem, reduceCtorEq, iff_false]
    exact present.mpr (Or.inl mem)
  · simp only [false_or, mem] at present
    simpa only [installLabels, if_neg mem, ne_eq, not_not] using not_congr present

theorem wotsNeeded_input {a : Address} (needed : WotsNeededSite a) :
    ∃ q f p, decode q = some f ∧ p ∈ f.inputs ∧ p.1 = a := by
  cases needed with
  | wots decoded _ mem => exact ⟨_, _, _, decoded, mem, rfl⟩
  | first decoded head _ => exact ⟨_, _, _, decoded, head_mem head, rfl⟩

theorem startSites_paired : PairedSites [topSite7 0, topSite7 1] := by
  intro q f decoded _ a ha b hb
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  exact ⟨fun h => (t7_input_top decoded ha h).2.2 b hb,
    fun h => (t7_input_top decoded hb h).2.2 a ha⟩

theorem startSites_bgsTop : BgsTopAllOrNone (fun a => a ∈ [topSite7 0, topSite7 1]) := by
  intro tree a ha hint
  exfalso
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · have h08 : headerField (topSite7 0) 0 8 = 32 := by decide
    rcases hint.2.1 with h | h | h | h | h | h <;> (rw [h08] at h; omega)
  · have h18 : headerField (topSite7 1) 0 8 = 32 := by decide
    rcases hint.2.1 with h | h | h | h | h | h <;> (rw [h18] at h; omega)

theorem startSites_wotsClosed : WotsAnchorClosed (fun a => a ∈ [topSite7 0, topSite7 1]) := by
  intro q f p decoded head needed present
  exfalso
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at present
  rw [(t7_input_top decoded (head_mem head) present).1] at needed
  obtain ⟨r, frame, x, decodedR, mem, eq⟩ := wotsNeeded_input needed
  exact keygen_not_input decodedR x mem eq

/-- The exposure invariant holds after the three start reveals. -/
theorem startSeen_exposure (root n0 n1 : BitVec 256) :
    ExposureInvariant (startSeen root n0 n1) := by
  let g : BlindCore.Table Address := fun _ => root
  let seen0 : BlindCore.Record Address := Function.update (fun _ => none) keygenRoot (some root)
  have inv0 : ExposureInvariant seen0 :=
    ⟨pairedExposed_keygen g, bgsTopAllOrNone_keygen g, wotsAnchorClosed_keygen g⟩
  refine (show ExposureInvariant (installLabels g [topSite7 0, topSite7 1] seen0) from
    ⟨installLabels_paired g _ seen0 inv0.1 startSites_paired,
      bgsTopAllOrNone_install g _ seen0 inv0.2.1 startSites_bgsTop,
      wotsAnchorClosed_install g _ seen0 inv0.2.2 startSites_wotsClosed⟩).congr ?_
  intro a
  by_cases h1 : a = topSite7 1
  · subst h1
    simp [startSeen, installLabels]
  · by_cases h0 : a = topSite7 0
    · subst h0
      simp [startSeen, installLabels, Function.update_of_ne h1]
    · simp [startSeen, installLabels, seen0, Function.update_of_ne h1, Function.update_of_ne h0,
        h0, h1]

theorem ExposureInvariant.request
    (hi : SecBlindGame.HighTable Address) (q : Query)
    (s : SecBlindGame.State Address) (inv : ExposureInvariant s.seen)
    (out : BitVec 256 × SecBlindGame.State Address)
    (run : out ∈ support (SecBlindGame.request decode hi q s)) :
    ExposureInvariant out.2.seen :=
  ⟨inv.1.request (closedExposure_of_invariants inv.2.1 inv.2.2) hi q out run,
    bgsTopAllOrNone_request hi q s inv.2.1 out run,
    wotsAnchorClosed_request hi q s inv.2.2 out run⟩

theorem readSignHash_seen (q : Query) (s : SecBlindGame.State Address)
    (out : BitVec 256 × SecBlindGame.State Address)
    (run : out ∈ support (readSignHash q s)) : out.2.seen = s.seen := by
  cases cached : s.cache q with
  | some y =>
    simp only [readSignHash, cached, mem_support_pure_iff] at run
    subst out; rfl
  | none =>
    simp only [readSignHash, cached, SecBlindGame.readResidual, mem_support_bind_iff,
      mem_support_pure_iff] at run
    obtain ⟨_, _, rfl⟩ := run; rfl

theorem readWotsGrind_seen (wire : Nat → Query) (l : Fin 4) (target fuel start : Nat)
    (s : SecBlindGame.State Address) (out : Option (Nat × BitVec 256) × SecBlindGame.State Address)
    (run : out ∈ support (readWotsGrind wire l target fuel start s)) :
    out.2.seen = s.seen := by
  induction fuel generalizing start s with
  | zero =>
    simp only [readWotsGrind, mem_support_pure_iff] at run
    subst out; rfl
  | succ fuel ih =>
    simp only [readWotsGrind, mem_support_bind_iff] at run
    obtain ⟨⟨answer, next⟩, step, rest⟩ := run
    split at rest
    · rw [mem_support_pure_iff] at rest
      subst out; exact readSignHash_seen _ _ _ step
    · exact (ih _ _ rest).trans (readSignHash_seen _ _ _ step)

/-! ### Root Non-Input Lemmas -/

set_option linter.unusedSimpArgs false in
open private decodeFrame_some publicLayout layoutAt Layout.frame Layout.parent slot
  address_injective from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem topRoot_not_input (tree : BitVec 64) {q : Query} {f : Frame Address}
    (frame : decode q = some f) {p : Address × BlindCore.Label} (mem : p ∈ f.inputs) :
    p.1 ≠ topAt 0 0 tree := by
  obtain ⟨layout, decoded, _, rfl⟩ := decodeFrame_some (decode_iff.mp frame).1
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
  change Layout.parent layout i ≠ _
  intro eq
  unfold publicLayout layoutAt at decoded
  split at decoded
  · cases decoded
  dsimp only at decoded
  split at decoded
  all_goals try split at decoded
  all_goals try split at decoded
  all_goals try split at decoded
  all_goals try cases decoded
  all_goals dsimp only at eq
  all_goals change _ = address (w0BgsTopMerge 0 0) tree at eq
  all_goals simp only [topAt, guardAt, edgeAt, chainAt, xmssAt, ownerAt] at eq
  all_goals try split at eq <;> try split at eq <;> try split at eq
  all_goals
    have header := congrArg BitVec.toNat (address_injective eq).1
    simp only [w0BgsTopMerge, w0PrfBgs, w0PrfWots, w0BgsGuard, w0BgsLeaf, w0BgsEdge,
      w0BgsMerge, w0WotsStep, w0WotsCompress, w0XmssNode, BitVec.toNat_ofNat] at header
    have level : slot q 8 4 < 16 := Nat.mod_lt _ (by decide)
    try split_ifs at header
    omega

set_option linter.unusedSimpArgs false in
open private decodeFrame_some publicLayout layoutAt Layout.frame Layout.parent slot
  address_injective from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem xmssRoot_not_input (l : Fin 4) (tree : BitVec 64)
    {q : Query} {f : Frame Address} (frame : decode q = some f)
    {p : Address × BlindCore.Label} (mem : p ∈ f.inputs) :
    p.1 ≠ xmssAt l.val (htH l) 0 tree := by
  obtain ⟨layout, decoded, _, rfl⟩ := decodeFrame_some (decode_iff.mp frame).1
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
  change Layout.parent layout i ≠ _
  intro eq
  have rootHeight : 8 ≤ htH l ∧ htH l < 16 := by fin_cases l <;> decide
  have root : xmssAt l.val (htH l) 0 tree = address (w0XmssNode l.val (htH l) 0) tree := by
    simp [xmssAt, show htH l ≠ 0 by omega]
  rw [root] at eq
  unfold publicLayout layoutAt at decoded
  split at decoded
  · cases decoded
  dsimp only at decoded
  split at decoded
  all_goals try split at decoded
  all_goals try split at decoded
  all_goals try split at decoded
  all_goals try cases decoded
  all_goals dsimp only at eq
  all_goals simp only [topAt, guardAt, edgeAt, chainAt, xmssAt, ownerAt] at eq
  all_goals try split at eq <;> try split at eq <;> try split at eq
  all_goals
    have header := congrArg BitVec.toNat (address_injective eq).1
    simp only [w0BgsTopMerge, w0PrfBgs, w0PrfWots, w0BgsGuard, w0BgsLeaf, w0BgsEdge,
      w0BgsMerge, w0WotsStep, w0WotsCompress, w0XmssNode, BitVec.toNat_ofNat] at header
    have layerBound : slot q 8 4 < 16 := Nat.mod_lt _ (by decide)
    have heightBound : slot q 12 4 < 16 := Nat.mod_lt _ (by decide)
    have layerSmall := l.isLt
    try split_ifs at header
    first
    | omega
    | have valid : SecBlindGame.ValidXmssMerge (slot q 8 4) (slot q 12 4) (slot q 16 12) := by
        assumption
      have layer : slot q 8 4 = l.val := by omega
      rw [layer, SecBlindGame.ValidXmssMerge, dif_pos l.isLt, Fin.eta] at valid
      have bound := valid.2.1
      omega

theorem htInput_not_input (d : HMsgDecoded) (l : Fin 4)
    (q : Query) (f : Frame Address) (p : Address × BlindCore.Label)
    (frame : decode q = some f) (mem : p ∈ f.inputs) :
    p.1 ≠ htInputSite d l := by
  fin_cases l
  · exact topRoot_not_input _ frame mem
  · exact xmssRoot_not_input 0 _ frame mem
  · exact xmssRoot_not_input 1 _ frame mem
  · exact xmssRoot_not_input 2 _ frame mem

/-! ### Hypertree `layerOpens` Shape, Pairing, and Closure -/

private theorem xor_one_div_two_nat (n : Nat) : (n ^^^ 1) / 2 = n / 2 := by
  have hx0 : ∀ k, (2 * k) ^^^ 1 = 2 * k + 1 := by
    intro k; apply Nat.eq_of_testBit_eq; intro i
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
  have hx1 : ∀ k, (2 * k + 1) ^^^ 1 = 2 * k := by
    intro k; have := congrArg (· ^^^ 1) (hx0 k); simpa [Nat.xor_assoc] using this.symm
  by_cases h : n % 2 = 0
  · have hn : n = 2 * (n / 2) := by omega
    conv_lhs => rw [hn, hx0]
    omega
  · have hn : n = 2 * (n / 2) + 1 := by omega
    conv_lhs => rw [hn, hx1]
    omega

theorem layerOpens_shape (d : HMsgDecoded) (l : Fin 4) (y : BitVec 256)
    {a : Address} (opened : a ∈ layerOpens d l y) :
    (∃ (c : Fin (htL l)) (step : Nat),
      receiptDigit l y c ≤ step ∧ step < htW l ∧
      a = chainAt l.val (htLeafIdx d.pos.val l) c.val step (htTreeAddr d.pos.val l)) ∨
    ∃ k p, k ≤ htH l ∧ p < 2 ^ (htH l - k) ∧
      p / 2 = htLeafIdx d.pos.val l / 2 ^ k / 2 ∧
      a = xmssAt l.val k p (htTreeAddr d.pos.val l) := by
  simp only [layerOpens, List.mem_append] at opened
  rcases opened with (chain | auth) | path
  · obtain ⟨c, _, member⟩ := List.mem_flatMap.mp chain
    obtain ⟨step, within, rfl⟩ := List.mem_map.mp member
    rw [List.mem_range'] at within
    obtain ⟨offset, bound, rfl⟩ := within
    exact Or.inl ⟨c, _, by omega, by omega, rfl⟩
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp auth
    exact Or.inr ⟨k.val, (htLeafIdx d.pos.val l / 2 ^ k.val) ^^^ 1, k.isLt.le,
      sibling_lt_pow (htLeafIdx_lt_pow d.pos.val l) k.isLt, xor_one_div_two_nat _, rfl⟩
  · obtain ⟨k, member, rfl⟩ := List.mem_map.mp path
    have hk : k ≤ htH l := Nat.le_of_lt_succ (List.mem_range.mp member)
    have hp : htLeafIdx d.pos.val l / 2 ^ k < 2 ^ (htH l - k) := by
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      rw [← pow_add, Nat.sub_add_cancel hk]
      exact htLeafIdx_lt_pow d.pos.val l
    exact Or.inr ⟨k, _, hk, hp, rfl, rfl⟩

open private address_injective from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem chainAt_position {l l' : Fin 4} {lf lf' c c' step step' : Nat}
    {t t' : BitVec 64}
    (leafBound : lf' < 4096) (eq : chainAt l.val lf c step t = chainAt l'.val lf' c' step' t') :
    l = l' ∧ lf % 4096 = lf' ∧ t = t' := by
  have hl := l.isLt
  have hl' := l'.isLt
  simp only [chainAt] at eq
  split at eq <;> split at eq <;>
    obtain ⟨header, tree⟩ := address_injective eq <;>
    have same := congrArg BitVec.toNat header <;>
    simp only [w0WotsStep, w0PrfWots, BitVec.toNat_ofNat] at same
  all_goals first | omega | exact ⟨Fin.ext (by omega), by omega, tree⟩

set_option linter.unusedSimpArgs false in
open private address_injective from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem xmssPair_position {l l' : Fin 4} {k p k' p' : Nat} {t t' : BitVec 64}
    (i : Fin 2) (valid : SecBlindGame.ValidXmssMerge l.val k p)
    (height : k' ≤ htH l') (position : p' < 2 ^ (htH l' - k'))
    (eq : xmssAt l.val (k - 1) (2 * p + i.val) t = xmssAt l'.val k' p' t') :
    l = l' ∧ t = t' ∧ k - 1 = k' ∧ 2 * p + i.val = p' := by
  have hl := l.isLt
  have hl' := l'.isLt
  have hH : htH l ≤ 10 := by fin_cases l <;> decide
  have hH' : htH l' ≤ 10 := by fin_cases l' <;> decide
  have hpow (j : Fin 4) (m : Nat) : 2 ^ (htH j - m) ≤ 1024 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le ..)).trans (by fin_cases j <;> decide)
  rw [SecBlindGame.ValidXmssMerge, dif_pos l.isLt, Fin.eta] at valid
  obtain ⟨positive, bounded, both⟩ := valid
  have idx := i.isLt
  have h2p : 2 * p + i.val < 4096 := (by omega : 2 * p + i.val ≤ 2 * p + 1).trans_lt
    (both.trans_le ((hpow l (k - 1)).trans (by decide)))
  have hp' : p' < 4096 := position.trans_le ((hpow l' k').trans (by decide))
  simp only [xmssAt] at eq
  split at eq <;> split at eq <;>
    obtain ⟨header, tree⟩ := address_injective eq <;>
    have same := congrArg BitVec.toNat header <;>
    simp only [w0WotsCompress, w0XmssNode, BitVec.toNat_ofNat] at same
  · have h1 : 28 + 2 ^ 8 * (l.val % 16) + 2 ^ 12 * ((2 * p + i.val) % 4096) + 2 ^ 24 * (t.toNat % 2 ^ 40) < 2 ^ 64 := by
      have := Nat.mod_lt t.toNat (by decide : 0 < 2 ^ 40); omega
    have h2 : 28 + 2 ^ 8 * (l'.val % 16) + 2 ^ 12 * (p' % 4096) + 2 ^ 24 * (t'.toNat % 2 ^ 40) < 2 ^ 64 := by
      have := Nat.mod_lt t'.toNat (by decide : 0 < 2 ^ 40); omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at same
    exact ⟨Fin.ext (by omega), tree, by omega, by omega⟩
  · have h1 : 28 + 2 ^ 8 * (l.val % 16) + 2 ^ 12 * ((2 * p + i.val) % 4096) + 2 ^ 24 * (t.toNat % 2 ^ 40) < 2 ^ 64 := by
      have := Nat.mod_lt t.toNat (by decide : 0 < 2 ^ 40); omega
    rw [Nat.mod_eq_of_lt h1] at same; omega
  · have h2 : 28 + 2 ^ 8 * (l'.val % 16) + 2 ^ 12 * (p' % 4096) + 2 ^ 24 * (t'.toNat % 2 ^ 40) < 2 ^ 64 := by
      have := Nat.mod_lt t'.toNat (by decide : 0 < 2 ^ 40); omega
    rw [Nat.mod_eq_of_lt h2] at same; omega
  · exact ⟨Fin.ext (by omega), tree, by omega, by omega⟩

set_option linter.unusedSimpArgs false in
open private address_injective from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem layerOpens_paired (d : HMsgDecoded) (l : Fin 4) (y : BitVec 256) :
    PairedSites (layerOpens d l y) := by
  intro q f frame narrow a ha b hb
  suffices all : ∀ a ∈ f.inputs, ∀ b ∈ f.inputs, a.1 ∈ layerOpens d l y →
      b.1 ∈ layerOpens d l y from ⟨all a ha b hb, all b hb a ha⟩
  intro a ha b hb opened
  have shape := layerOpens_shape d l y opened
  cases narrowInputs_cases frame narrow with
  | top lvl p tree level pos sites =>
    obtain ⟨i, hi⟩ := sites a ha
    rcases shape with ⟨c, step, _, _, eq⟩ | ⟨k, p', _, _, _, eq⟩
    all_goals
      rw [hi] at eq
      simp only [topAt, ownerAt, chainAt, xmssAt, show 0 ≠ rowDepth 0 by decide, if_false] at eq
      split at eq <;> (try split at eq) <;> (try split at eq) <;>
        have header := congrArg BitVec.toNat (address_injective eq).1 <;>
        simp only [w0BgsTopMerge, w0BgsMerge, w0PrfWots, w0WotsStep, w0WotsCompress,
          w0XmssNode, BitVec.toNat_ofNat] at header <;> omega
  | wots l' lf tree _ sites =>
    obtain ⟨i, hi⟩ := sites a ha
    obtain ⟨j, hj⟩ := sites b hb
    rw [hj]
    rcases shape with ⟨c, step, lower, upper, eq⟩ | ⟨k, p, _, _, _, eq⟩
    · rw [hi] at eq
      have lfBound : htLeafIdx d.pos.val l < 4096 :=
        (htLeafIdx_lt_pow d.pos.val l).trans_le (by fin_cases l <;> decide)
      obtain ⟨rfl, leaf, treeEq⟩ := chainAt_position lfBound eq
      have normalized : chainAt l'.val lf j.val (htW l' - 1) tree =
          chainAt l'.val (lf % 4096) j.val (htW l' - 1) tree := by
        simp only [chainAt, w0PrfWots, w0WotsStep, Nat.mod_mod]
      rw [normalized, leaf, treeEq]
      exact layerOpens_endpoint d l' y (receiptValid_of_below (lower.trans_lt upper)) j
    · rw [hi] at eq
      simp only [chainAt, xmssAt] at eq
      split at eq <;> split at eq <;>
        have header := congrArg BitVec.toNat (address_injective eq).1 <;>
        simp only [w0PrfWots, w0WotsStep, w0WotsCompress, w0XmssNode,
          BitVec.toNat_ofNat] at header <;> omega
  | xmss l' k p tree _ valid sites =>
    obtain ⟨i, hi⟩ := sites a ha
    obtain ⟨j, hj⟩ := sites b hb
    rw [hj]
    rcases shape with ⟨c, step, _, _, eq⟩ | ⟨k', p', height, position, active, eq⟩
    · rw [hi] at eq
      simp only [chainAt, xmssAt] at eq
      split at eq <;> split at eq <;>
        have header := congrArg BitVec.toNat (address_injective eq).1 <;>
        simp only [w0PrfWots, w0WotsStep, w0WotsCompress, w0XmssNode,
          BitVec.toNat_ofNat] at header <;> omega
    · rw [hi] at eq
      obtain ⟨rfl, rfl, rfl, pos⟩ := xmssPair_position i valid height position eq
      rw [SecBlindGame.ValidXmssMerge, dif_pos l'.isLt, Fin.eta] at valid
      obtain ⟨positive, bounded, _⟩ := valid
      have level : k - 1 < htH l' := by omega
      have same : htLeafIdx d.pos.val l' / 2 ^ (k - 1) / 2 = p := by
        rw [← active, ← pos]; have index := i.isLt; omega
      exact layerOpens_child_pair d l' y ⟨k - 1, level⟩ p same j

/-! ### `bgsOpens` Pairing, `BgsTopAllOrNone`, and Vacuous `WotsAnchorClosed` -/

theorem bgsOpens_tree_and_header (d : HMsgDecoded) {a : Address} (mem : a ∈ bgsOpens d) :
    a.extractLsb' 64 64 = bgsTree d ∧ IsBgsHeader a := by
  rcases List.mem_append.mp mem with htop | hrounds
  · obtain ⟨lvl, _, hmap⟩ := List.mem_flatMap.mp htop
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hmap
    simp only [topAt]
    split
    · have hd : 0 ≠ rowDepth 0 := by decide
      simp only [ownerAt, hd, ↓reduceIte, addr_tree_eq, IsBgsHeader, field_at, w0BgsMerge,
        BitVec.toNat_ofNat, true_and]
      right; right; right; right; left; omega
    · simp only [addr_tree_eq, IsBgsHeader, field_at, w0BgsTopMerge, BitVec.toNat_ofNat, true_and]
      right; right; right; right; right; split_ifs <;> omega
  · obtain ⟨ri, _, hown⟩ := List.mem_flatMap.mp hrounds
    simp only [bgsOwnerOpens, List.mem_append] at hown
    rcases hown with (ho | hg) | he
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp ho
      simp only [ownerAt]; split
      · simp only [addr_tree_eq, IsBgsHeader, field_at, w0BgsLeaf, BitVec.toNat_ofNat, true_and]
        right; right; left; omega
      · simp only [addr_tree_eq, IsBgsHeader, field_at, w0BgsMerge, BitVec.toNat_ofNat, true_and]
        right; right; right; right; left; omega
    · split at hg
      · obtain ⟨st, _, rfl⟩ := List.mem_map.mp hg
        simp only [guardAt]; split
        · simp only [addr_tree_eq, IsBgsHeader, field_at, w0PrfBgs, BitVec.toNat_ofNat, true_and]
          left; omega
        · simp only [addr_tree_eq, IsBgsHeader, field_at, w0BgsGuard, BitVec.toNat_ofNat, true_and]
          right; left; omega
      · cases hg
    · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp he
      have hedge {dep idx st : Nat} :
          (edgeAt ri.val (bgsOwner d ri).addr dep idx st (bgsTree d)).extractLsb' 64 64 = bgsTree d ∧
          IsBgsHeader (edgeAt ri.val (bgsOwner d ri).addr dep idx st (bgsTree d)) := by
        simp only [edgeAt]; split
        · simp only [ownerAt]; split
          · simp only [addr_tree_eq, IsBgsHeader, field_at, w0BgsLeaf, BitVec.toNat_ofNat, true_and]
            right; right; left; omega
          · simp only [addr_tree_eq, IsBgsHeader, field_at, w0BgsMerge, BitVec.toNat_ofNat, true_and]
            right; right; right; right; left; omega
        · simp only [addr_tree_eq, IsBgsHeader, field_at, w0BgsEdge, BitVec.toNat_ofNat, true_and]
          right; right; right; left; omega
      rcases List.mem_append.mp hk with hact | hsib
      · obtain ⟨st, _, rfl⟩ := List.mem_map.mp hact; exact hedge
      · obtain ⟨st, _, rfl⟩ := List.mem_map.mp hsib; exact hedge

private theorem chainAt_not_bgsHeader (l lf c st : Nat) (t : BitVec 64) :
    ¬ IsBgsHeader (chainAt l lf c st t) := by
  intro h; simp only [chainAt] at h
  split at h <;>
    (rcases h with h | h | h | h | h | h <;>
      simp only [field_at, w0PrfWots, w0WotsStep, BitVec.toNat_ofNat] at h <;> omega)

private theorem xmssAt_not_bgsHeader (l k p : Nat) (t : BitVec 64) :
    ¬ IsBgsHeader (xmssAt l k p t) := by
  intro h; simp only [xmssAt] at h
  split at h <;>
    (rcases h with h | h | h | h | h | h <;>
      simp only [field_at, w0WotsCompress, w0XmssNode, BitVec.toNat_ofNat] at h <;> omega)

theorem bgsOpens_paired (d : HMsgDecoded) : PairedSites (bgsOpens d) := by
  intro q f frame narrow a ha b hb
  suffices all : ∀ a ∈ f.inputs, ∀ b ∈ f.inputs, a.1 ∈ bgsOpens d →
      b.1 ∈ bgsOpens d from ⟨all a ha b hb, all b hb a ha⟩
  intro a ha b hb opened
  obtain ⟨htree, hhdr⟩ := bgsOpens_tree_and_header d opened
  cases narrowInputs_cases frame narrow with
  | top lvl p tree hlt hp sites =>
    obtain ⟨i, hi⟩ := sites a ha
    obtain ⟨j, hj⟩ := sites b hb
    have ha_tree : a.1.extractLsb' 64 64 = tree := by
      rw [hi]; simp only [topAt]; split
      · simp only [ownerAt, show 0 ≠ rowDepth 0 by decide, ↓reduceIte, addr_tree_eq]
      · exact addr_tree_eq _ _
    have ht : tree = bgsTree d := ha_tree.symm.trans htree
    rw [hj, ht]
    apply mem_bgsOpens_top (by omega)
    have := j.isLt; rw [pow_succ]; omega
  | wots l lf tree _ sites =>
    obtain ⟨i, hi⟩ := sites a ha
    rw [hi] at hhdr
    exact (chainAt_not_bgsHeader _ _ _ _ _ hhdr).elim
  | xmss l k p tree _ _ sites =>
    obtain ⟨i, hi⟩ := sites a ha
    rw [hi] at hhdr
    exact (xmssAt_not_bgsHeader _ _ _ _ hhdr).elim

theorem bgsOpens_bgsTop (d : HMsgDecoded) : BgsTopAllOrNone (fun a => a ∈ bgsOpens d) := by
  intro tree a ha hint lvl hl p hp
  have ht : tree = bgsTree d := hint.1.symm.trans (bgsOpens_tree_and_header d ha).1
  rw [ht]
  exact mem_bgsOpens_top hl hp

set_option linter.unusedSimpArgs false in
open private decodeFrame_some publicLayout layoutAt Layout.frame Layout.parent slot
  from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem wotsNeeded_not_bgsHeader {a : Address} (needed : WotsNeededSite a) : ¬ IsBgsHeader a := by
  induction needed with
  | @wots q f p decoded hkind mem =>
    obtain ⟨lay, layout, _, rfl⟩ := decodeFrame_some (decode_iff.mp decoded).1
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
    unfold publicLayout layoutAt at layout
    split at layout
    · cases layout
    dsimp only at layout
    split at layout
    all_goals try split at layout
    all_goals try split at layout
    all_goals try split at layout
    all_goals try cases layout
    all_goals
      try (exfalso
           have : kindOf q = 1 ∨ kindOf q = 2 ∨ kindOf q = 3 ∨ kindOf q = 4 ∨ kindOf q = 5 ∨ kindOf q = 6 := by
             first | exact Or.inl (by assumption)
                   | exact Or.inr (Or.inl (by assumption))
                   | exact Or.inr (Or.inr (Or.inl (by assumption)))
                   | exact Or.inr (Or.inr (Or.inr (Or.inl (by assumption))))
                   | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by assumption)))))
                   | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by assumption)))))
           omega)
    · exact chainAt_not_bgsHeader _ _ _ _ _
    · exact xmssAt_not_bgsHeader _ _ _ _
  | @first q f p decoded head _ ih =>
    obtain ⟨lay, layout, _, rfl⟩ := decodeFrame_some (decode_iff.mp decoded).1
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (head_mem head)
    have hpub : tagOf q = 0 := (decoded_public decoded).1
    have h08 : headerField (address (word0Of q) (queryTree q)) 0 8 = 4 * kindOf q := by
      simp only [field_at]
      have htag : (word0Of q).toNat % 4 = 0 := hpub
      change (word0Of q).toNat / 1 % 256 = 4 * ((word0Of q).toNat / 4 % 64)
      omega
    have hk_ne : kindOf q ≠ 1 ∧ kindOf q ≠ 2 ∧ kindOf q ≠ 3 ∧ kindOf q ≠ 4 ∧ kindOf q ≠ 5 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hk <;> apply ih <;>
        (change IsBgsHeader (address (word0Of q) (queryTree q)); unfold IsBgsHeader; rw [h08, hk]; omega)
    have hkind : kindOf q = 6 ∨ kindOf q = 7 ∨ kindOf q = 8 := by
      by_contra hnone
      simp only [not_or] at hnone
      unfold publicLayout layoutAt at layout
      rw [if_neg (not_not.mpr hpub)] at layout
      dsimp only at layout
      split at layout <;> first | omega | cases layout
    rcases hkind with hk | hk | hk
    · simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte,
        Option.some.injEq] at layout
      subst layout; exact chainAt_not_bgsHeader _ _ _ _ _
    · simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte] at layout
      split at layout
      · injection layout with h; subst h; exact chainAt_not_bgsHeader _ _ _ _ _
      · cases layout
    · simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte] at layout
      split at layout
      · injection layout with h; subst h; exact xmssAt_not_bgsHeader _ _ _ _
      · cases layout

theorem bgsOpens_wotsClosed (d : HMsgDecoded) : WotsAnchorClosed (fun a => a ∈ bgsOpens d) := by
  intro q f p decoded head needed active
  exact (wotsNeeded_not_bgsHeader (WotsNeededSite.first decoded head needed)
    (bgsOpens_tree_and_header d active).2).elim

theorem layerOpens_bgsTop (d : HMsgDecoded) (l : Fin 4) (y : BitVec 256) :
    BgsTopAllOrNone (fun a => a ∈ layerOpens d l y) := by
  intro tree a ha hint
  rcases layerOpens_shape d l y ha with ⟨c, step, _, _, rfl⟩ | ⟨k, p, _, _, _, rfl⟩
  · exact (chainAt_not_bgsHeader _ _ _ _ _ hint.2.1).elim
  · exact (xmssAt_not_bgsHeader _ _ _ _ hint.2.1).elim

theorem earlySites_bgsTop (d : HMsgDecoded) (l : Fin 4) :
    BgsTopAllOrNone (fun a => a ∈ earlySites d l) := by
  intro tree a ha hint lvl hl p hp
  rcases List.mem_cons.mp ha with rfl | hpre
  · exfalso
    fin_cases l
    · change (topAt 0 0 (bgsTree d)).extractLsb' 64 64 = tree ∧ _ ∧ topAt 0 0 (bgsTree d) ≠ topAt 0 0 tree at hint
      have ht : bgsTree d = tree := by
        simpa only [topAt, show (0 : Nat) ≠ 5 by decide, show (0 : Nat) ≠ 4 by decide, ↓reduceIte, addr_tree_eq] using hint.1
      exact hint.2.2 (ht ▸ rfl)
    · exact xmssAt_not_bgsHeader _ _ _ _ hint.2.1
    · exact xmssAt_not_bgsHeader _ _ _ _ hint.2.1
    · exact xmssAt_not_bgsHeader _ _ _ _ hint.2.1
  · exact List.mem_cons_of_mem _ (layerOpens_bgsTop d l 0 tree a hpre hint lvl hl p hp)

/-! ### `layerOpens` WOTS Anchor Closure -/

def WotsStepBound (a : Address) : Prop :=
  headerField a 2 6 = 6 → ∀ l : Fin 4, headerField a 8 4 = l.val →
    headerField a 32 8 + 1 < htW l

theorem wotsStep_fields (l lf c step : Nat) (tree : BitVec 64) :
    let a := address (w0WotsStep l lf c step) tree
    headerField a 2 6 = 6 ∧ headerField a 8 4 = l % 16 ∧ headerField a 32 8 = step % 256 := by
  simp only [field_at, w0WotsStep, BitVec.toNat_ofNat]
  omega

open private publicLayout layoutAt from ShrincsGolfCandidate.F5_2871.SecBlindGame in
private theorem kindOf_decoded {q : Query}
    (hpub : tagOf q = 0) (layout : (publicLayout q).isSome = true) :
    kindOf q = 1 ∨ kindOf q = 2 ∨ kindOf q = 3 ∨ kindOf q = 4 ∨
    kindOf q = 5 ∨ kindOf q = 6 ∨ kindOf q = 7 ∨ kindOf q = 8 := by
  by_contra hnone
  simp only [not_or] at hnone
  unfold publicLayout layoutAt at layout
  rw [if_neg (not_not.mpr hpub)] at layout
  dsimp only at layout
  split at layout <;> first | omega | cases layout

private theorem guardAt_not_kind6 (ri ow lf st : Nat) (tree : BitVec 64)
    (hk : headerField (guardAt ri ow lf st tree) 2 6 = 6) : False := by
  unfold guardAt at hk; split at hk <;>
    simp only [field_at, w0PrfBgs, w0BgsGuard, BitVec.toNat_ofNat] at hk <;> omega

private theorem ownerAt_not_kind6 (ri ow d p : Nat) (tree : BitVec 64)
    (hk : headerField (ownerAt ri ow d p tree) 2 6 = 6) : False := by
  unfold ownerAt at hk; split at hk <;>
    simp only [field_at, w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at hk <;> omega

private theorem edgeAt_not_kind6 (ri ow d idx st : Nat) (tree : BitVec 64)
    (hk : headerField (edgeAt ri ow d idx st tree) 2 6 = 6) : False := by
  unfold edgeAt at hk; split at hk
  · exact ownerAt_not_kind6 ri ow (d + 1) idx tree hk
  · simp only [field_at, w0BgsEdge, BitVec.toNat_ofNat] at hk; omega

private theorem topAt_not_kind6 (lvl p : Nat) (tree : BitVec 64)
    (hk : headerField (topAt lvl p tree) 2 6 = 6) : False := by
  unfold topAt at hk; split at hk
  · exact ownerAt_not_kind6 0 p 0 0 tree hk
  · simp only [field_at, w0BgsTopMerge, BitVec.toNat_ofNat] at hk; split_ifs at hk <;> omega

set_option linter.unusedSimpArgs false in
open private decodeFrame_some publicLayout layoutAt Layout.frame Layout.parent slot
  from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem decoded_parent_wotsBound {q : Query} {f : Frame Address}
    (decoded : decode q = some f) (valid : WotsStepBound f.site)
    {a : Address × BlindCore.Label} (mem : a ∈ f.inputs) :
    WotsStepBound a.1 := by
  obtain ⟨lay, layout, _, rfl⟩ := decodeFrame_some (decode_iff.mp decoded).1
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
  have hpub : tagOf q = 0 := (decoded_public decoded).1
  intro kind l layer
  rcases kindOf_decoded hpub (by rw [layout]; rfl) with hk | hk | hk | hk | hk | hk | hk | hk
  · simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte,
      Option.some.injEq] at layout
    subst layout
    exact (guardAt_not_kind6 _ _ _ _ _ kind).elim
  · simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte] at layout
    by_cases h5 : slot q 8 4 = 5
    · simp only [h5, ↓reduceIte, Option.some.injEq] at layout
      subst layout; dsimp only [Layout.parent] at kind
      split at kind
      · exact (guardAt_not_kind6 _ _ _ _ _ kind).elim
      · exact (ownerAt_not_kind6 _ _ _ _ _ kind).elim
    · by_cases h11 : slot q 8 4 = 11
      · simp only [h11, show (11 : Nat) ≠ 5 by decide, ↓reduceIte, Option.some.injEq] at layout
        subst layout
        exact (guardAt_not_kind6 _ _ _ _ _ kind).elim
      · by_cases hlt : slot q 8 4 < 11
        · simp only [h5, h11, hlt, ↓reduceIte, Option.some.injEq] at layout
          subst layout
          exact (ownerAt_not_kind6 _ _ _ _ _ kind).elim
        · simp only [h5, h11, hlt, ↓reduceIte, reduceCtorEq] at layout
  · simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte,
      Option.some.injEq] at layout
    subst layout
    exact (edgeAt_not_kind6 _ _ _ _ _ _ kind).elim
  · simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte] at layout
    split at layout
    · injection layout with h; subst h
      exact (edgeAt_not_kind6 _ _ _ _ _ _ kind).elim
    · cases layout
  · simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte] at layout
    split at layout
    · injection layout with h; subst h
      exact (topAt_not_kind6 5 _ _ kind).elim
    · split at layout
      · injection layout with h; subst h
        exact (topAt_not_kind6 (slot q 8 4 + 1) _ _ kind).elim
      · cases layout
  · simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte,
      Option.some.injEq] at layout
    subst layout; dsimp only [Layout.parent] at kind layer ⊢
    by_cases h0 : slot q 32 8 = 0
    · simp only [chainAt, h0, ↓reduceIte, field_at, w0PrfWots, BitVec.toNat_ofNat] at kind
      omega
    · have hs : slot q 32 8 < 256 := Nat.mod_lt _ (by decide)
      have hl : slot q 8 4 < 16 := Nat.mod_lt _ (by decide)
      obtain ⟨_, layerAt, stepAt⟩ :=
        wotsStep_fields (slot q 8 4) (slot q 12 12) (slot q 24 8) (slot q 32 8 - 1) (queryTree q)
      rw [chainAt, if_neg h0, layerAt, Nat.mod_eq_of_lt hl] at layer
      change WotsStepBound (address (word0Of q) (queryTree q)) at valid
      unfold WotsStepBound at valid
      simp only [field_at] at valid
      have bounded : slot q 32 8 + 1 < htW l := valid hk l layer
      rw [chainAt, if_neg h0, stepAt, Nat.mod_eq_of_lt (by omega : slot q 32 8 - 1 < 256)]
      omega
  · simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte] at layout
    split at layout
    · rename_i hlayer
      injection layout with h; subst h; dsimp only [Layout.parent] at kind layer ⊢
      let l' : Fin 4 := ⟨slot q 8 4, hlayer⟩
      have hnz : ∀ j : Fin 4, ¬ htW j - 1 = 0 := fun j => by fin_cases j <;> decide
      have nonzero : ¬ htW l' - 1 = 0 := hnz l'
      have width (l₀ : Fin 4) : htW l₀ ≤ 69 := by fin_cases l₀ <;> decide
      obtain ⟨_, layerAt, stepAt⟩ :=
        wotsStep_fields l'.val (slot q 12 12) i.val (htW l' - 1 - 1) (queryTree q)
      have small : l'.val < 16 := l'.isLt.trans (by decide)
      have same : l' = l := by
        apply Fin.ext
        rw [chainAt, if_neg nonzero, layerAt, Nat.mod_eq_of_lt small] at layer
        exact layer
      have step : htW l' - 1 - 1 < 256 := by have := width l'; omega
      rw [chainAt, if_neg nonzero, stepAt, Nat.mod_eq_of_lt step, ← same]
      have strict (layer : Fin 4) : htW layer - 1 - 1 + 1 < htW layer := by
        fin_cases layer <;> decide
      exact strict l'
    · cases layout
  · simp only [publicLayout, layoutAt, hpub, hk, ne_eq, not_true_eq_false, ↓reduceIte] at layout
    split at layout
    · injection layout with h; subst h; dsimp only [Layout.parent] at kind
      unfold xmssAt at kind
      split at kind <;> simp only [field_at, w0WotsCompress, w0XmssNode, BitVec.toNat_ofNat] at kind <;> omega
    · cases layout

set_option linter.unusedSimpArgs false in
theorem wotsNeeded_wotsBound {a : Address} (needed : WotsNeededSite a) : WotsStepBound a := by
  induction needed with
  | first decoded head _ ih => exact decoded_parent_wotsBound decoded ih (head_mem head)
  | @wots q f p frame hkind mem =>
    intro kind l layer
    have hnarrow : wideOutput q = false := by
      rcases hkind with h | h <;> simp [wideOutput, h]
    cases narrowInputs_cases frame hnarrow with
    | wots l' lf tree _ sites =>
      obtain ⟨i, eq⟩ := sites p mem
      have nonzero : htW l' - 1 ≠ 0 := by fin_cases l' <;> decide
      have small : l'.val < 16 := l'.isLt.trans (by decide)
      have step : htW l' - 1 - 1 < 256 := by fin_cases l' <;> decide
      have fields := wotsStep_fields l'.val lf i.val (htW l' - 1 - 1) tree
      dsimp only at fields
      rw [eq, chainAt, if_neg nonzero, fields.2.1, Nat.mod_eq_of_lt small] at layer
      have same : l' = l := Fin.ext layer
      subst l
      rw [eq, chainAt, if_neg nonzero, fields.2.2, Nat.mod_eq_of_lt step]
      fin_cases l' <;> decide
    | top _ _ _ _ _ sites | xmss _ _ _ _ _ _ sites =>
      obtain ⟨i, eq⟩ := sites p mem
      rw [eq] at kind
      simp only [topAt, xmssAt, ownerAt] at kind
      all_goals try split at kind <;> try split at kind <;> try split at kind
      all_goals
        simp only [field_at, w0BgsTopMerge, w0BgsMerge, w0BgsLeaf,
          w0XmssNode, w0WotsCompress, BitVec.toNat_ofNat] at kind
        try split_ifs at kind
        omega

set_option linter.unusedSimpArgs false in
open private address_injective from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem chainAt_coordinates {l lf c step l' lf' c' step' : Nat} {t t' : BitVec 64}
    (bound : step ≤ 256) (bound' : step' ≤ 256)
    (eq : chainAt l lf c step t = chainAt l' lf' c' step' t') :
    l % 16 = l' % 16 ∧ lf % 4096 = lf' % 4096 ∧ c % 256 = c' % 256 ∧
      step = step' ∧ t = t' := by
  simp only [chainAt] at eq
  split at eq <;> split at eq <;>
    obtain ⟨header, tree⟩ := address_injective eq <;>
    have same := congrArg BitVec.toNat header <;>
    simp only [w0WotsStep, w0PrfWots, BitVec.toNat_ofNat] at same
  all_goals first | omega | exact ⟨by omega, by omega, by omega, by omega, tree⟩

set_option linter.unusedSimpArgs false in
open private decodeFrame_some publicLayout layoutAt Layout.frame Layout.parent Layout.serialize
  slot address_injective from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem layerOpens_wotsClosed_bound (d : HMsgDecoded) (l : Fin 4) (y : BitVec 256)
    (q : Query) (f : Frame Address) (p : Address × BlindCore.Label) (frame : decode q = some f)
    (head : f.inputs.head? = some p) (needed : WotsStepBound f.site)
    (active : p.1 ∈ layerOpens d l y) : f.site ∈ layerOpens d l y := by
  obtain ⟨lay, layout, serialized, rfl⟩ := decodeFrame_some (decode_iff.mp frame).1
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp (head_mem head)
  have shape := layerOpens_shape d l y active
  clear head active frame
  have leafSmall : htLeafIdx d.pos.val l < 4096 :=
    (htLeafIdx_lt_pow d.pos.val l).trans_le (by fin_cases l <;> decide)
  have width : htW l ≤ 69 := by fin_cases l <;> decide
  have layerSmall : l.val < 16 := l.isLt.trans (by decide)
  have cSmall (c : Fin (htL l)) : c.val < 256 :=
    c.isLt.trans_le ((htL_le_23 l).trans (by decide))
  unfold publicLayout layoutAt at layout
  split at layout
  · cases layout
  dsimp only at layout
  split at layout
  all_goals try split at layout
  all_goals try split at layout
  all_goals try split at layout
  all_goals try cases layout
  all_goals dsimp only [Layout.frame, Layout.serialize] at serialized needed ⊢
  all_goals dsimp only at shape
  all_goals
    rcases shape with ⟨c, step, low, high, eq⟩ | ⟨k, p', height, position, path, eq⟩
  all_goals
    try (exfalso
         clear * - eq
         simp only [topAt, guardAt, edgeAt, chainAt, xmssAt, ownerAt] at eq
         (try split at eq) <;> (try split at eq) <;> (try split at eq) <;>
           have header := congrArg BitVec.toNat (address_injective eq).1 <;>
           simp only [w0BgsTopMerge, w0BgsMerge, w0BgsLeaf, w0BgsEdge, w0PrfBgs,
             w0BgsGuard, w0PrfWots, w0WotsStep, w0XmssNode, w0WotsCompress, BitVec.toNat_ofNat] at header <;>
           omega)
  · have hs : slot q 32 8 < 256 := Nat.mod_lt _ (by decide)
    obtain ⟨layer, leaf, column, rfl, tree⟩ :=
      chainAt_coordinates hs.le (by omega : step ≤ 256) eq
    rw [Nat.mod_eq_of_lt (by exact Nat.mod_lt _ (by decide) : slot q 8 4 < 16),
      Nat.mod_eq_of_lt layerSmall] at layer
    rw [Nat.mod_eq_of_lt (by exact Nat.mod_lt _ (by decide) : slot q 12 12 < 4096),
      Nat.mod_eq_of_lt leafSmall] at leaf
    rw [Nat.mod_eq_of_lt (by exact Nat.mod_lt _ (by decide) : slot q 24 8 < 256),
      Nat.mod_eq_of_lt (cSmall c)] at column
    have header := congrArg word0Of serialized
    simp only [reqWotsStep, word0Of_qBlock1] at header
    rw [layer, leaf, column] at header
    rw [header, tree] at needed ⊢
    obtain ⟨kind, lfield, sfield⟩ :=
      wotsStep_fields l.val (htLeafIdx d.pos.val l) c.val (slot q 32 8) (htTreeAddr d.pos.val l)
    rw [Nat.mod_eq_of_lt layerSmall] at lfield
    rw [Nat.mod_eq_of_lt hs] at sfield
    have top := needed kind l lfield
    rw [sfield] at top
    have shown := layerOpens_chain d l y c (slot q 32 8 + 1) (by omega) top
    simpa only [chainAt, if_neg (by omega : slot q 32 8 + 1 ≠ 0), Nat.add_sub_cancel] using shown
  · rename_i hlayer _
    let l' : Fin 4 := ⟨slot q 8 4, hlayer⟩
    have hwidth (layer : Fin 4) : htW layer ≤ 69 := by fin_cases layer <;> decide
    obtain ⟨layer, leaf, _, _, tree⟩ := chainAt_coordinates
      (by have := hwidth l'; omega : htW l' - 1 ≤ 256) (by omega : step ≤ 256) eq
    rw [Nat.mod_eq_of_lt (by exact Nat.mod_lt _ (by decide) : slot q 8 4 < 16),
      Nat.mod_eq_of_lt layerSmall] at layer
    rw [Nat.mod_eq_of_lt (by exact Nat.mod_lt _ (by decide) : slot q 12 12 < 4096),
      Nat.mod_eq_of_lt leafSmall] at leaf
    have header := congrArg word0Of serialized
    simp only [reqWotsCompress, word0Of_qBlock6] at header
    rw [layer, leaf, tree] at header
    rw [header, tree]
    have opened := layerOpens_path d l y 0 (Nat.zero_le _)
    rw [pow_zero, Nat.div_one, xmssAt, if_pos (show (0 : Nat) = 0 from rfl)] at opened
    exact opened
  · have valid : SecBlindGame.ValidXmssMerge (slot q 8 4) (slot q 12 4) (slot q 16 12) := by
      assumption
    have layerBound : slot q 8 4 < 4 := by
      unfold SecBlindGame.ValidXmssMerge at valid
      split at valid <;> first | assumption | contradiction
    let l' : Fin 4 := ⟨slot q 8 4, layerBound⟩
    obtain ⟨layers, tree, level, pos⟩ :=
      xmssPair_position (l := l') (l' := l) (k := slot q 12 4) (p := slot q 16 12)
        (k' := k) (p' := p') (t := queryTree q) (t' := htTreeAddr d.pos.val l)
        i valid height position eq
    have sameLayer : slot q 8 4 = l.val := congrArg Fin.val layers
    have header := congrArg word0Of serialized
    simp only [reqXmssNode, word0Of_qBlock1] at header
    rw [sameLayer] at header
    rw [header, tree]
    rw [SecBlindGame.ValidXmssMerge, dif_pos layerBound] at valid
    have h := valid.2.1
    change slot q 12 4 ≤ htH l' at h
    rw [layers] at h
    have kPos := valid.1
    have parent : htLeafIdx d.pos.val l / 2 ^ slot q 12 4 = slot q 16 12 := by
      have index := i.isLt
      rw [← level, ← pos] at path
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ slot q 12 4), pow_succ, ← Nat.div_div_eq_div_mul]
      omega
    have opened := layerOpens_path d l y (slot q 12 4) h
    rw [parent, xmssAt, if_neg (by omega : slot q 12 4 ≠ 0)] at opened
    exact opened

theorem layerOpens_wotsClosed (d : HMsgDecoded) (l : Fin 4) (y : BitVec 256) :
    WotsAnchorClosed (fun a => a ∈ layerOpens d l y) :=
  fun q f p frame head needed active =>
    layerOpens_wotsClosed_bound d l y q f p frame head (wotsNeeded_wotsBound needed) active

theorem earlySites_paired (d : HMsgDecoded) (l : Fin 4) : PairedSites (earlySites d l) := by
  intro q f frame narrow a ha b hb
  simp only [earlySites, List.mem_cons, htInput_not_input d l q f a frame ha,
    htInput_not_input d l q f b frame hb, false_or]
  exact layerOpens_paired d l 0 q f frame narrow a ha b hb

theorem earlySites_wotsClosed (d : HMsgDecoded) (l : Fin 4) :
    WotsAnchorClosed (fun a => a ∈ earlySites d l) := by
  intro q f p frame head needed opened
  change p.1 ∈ htInputSite d l :: preMerkleSites d l at opened
  rcases List.mem_cons.mp opened with same | prior
  · exact (htInput_not_input d l q f p frame (head_mem head) same).elim
  · exact List.mem_cons_of_mem _ (layerOpens_wotsClosed d l 0 q f p frame head needed prior)

/-! ### Unconditional Exposure Invariant Preservation Across `blindGame` -/

theorem openLayer_exposure (d : HMsgDecoded) (l : Fin 4)
    (s : SecBlindGame.State Address) (inv : ExposureInvariant s.seen)
    (out : Option (HtLayerSig l) × Nat × SecBlindGame.State Address)
    (run : out ∈ support (openLayer d l s)) : ExposureInvariant out.2.2.seen := by
  simp only [openLayer, mem_support_bind_iff] at run
  obtain ⟨seen, pre, ⟨found, next⟩, step, rest⟩ := run
  have preInv := inv.expose pre (earlySites_paired d l) (earlySites_bgsTop d l) (earlySites_wotsClosed d l)
  have same := readWotsGrind_seen _ _ _ _ _ _ _ step
  have opened : ExposureInvariant next.seen := by rw [same]; exact preInv
  cases found with
  | none =>
    simp only [mem_support_pure_iff] at rest
    subst out; exact opened
  | some hit =>
    simp only [mem_support_bind_iff, mem_support_pure_iff] at rest
    obtain ⟨seen, openedSites, rfl⟩ := rest
    exact opened.expose openedSites (layerOpens_paired d l hit.2)
      (layerOpens_bgsTop d l hit.2) (layerOpens_wotsClosed d l hit.2)

theorem openSign_exposure (row : Row) (s : SecBlindGame.State Address)
    (inv : ExposureInvariant s.seen)
    (out : Option (Bytes SIG_BYTES) × Nat × SecBlindGame.State Address)
    (run : out ∈ support ((openSign tgt) row s)) : ExposureInvariant out.2.2.seen := by
  cases stop : (SecAdvance.stop tgt) row with
  | none =>
    simp only [openSign, stop, mem_support_pure_iff] at run
    subst out; exact inv
  | some ctr =>
    simp only [openSign, stop, mem_support_bind_iff] at run
    obtain ⟨⟨first, fee0, s0⟩, run0, rest⟩ := run
    have inv0 := openLayer_exposure _ 0 s inv (first, fee0, s0) run0
    cases first with
    | none => simp only [mem_support_pure_iff] at rest; subst out; exact inv0
    | some l0 =>
      rw [mem_support_bind_iff] at rest
      obtain ⟨⟨second, fee1, s1⟩, run1, rest⟩ := rest
      have inv1 := openLayer_exposure _ 1 s0 inv0 (second, fee1, s1) run1
      cases second with
      | none => simp only [mem_support_pure_iff] at rest; subst out; exact inv1
      | some l1 =>
        rw [mem_support_bind_iff] at rest
        obtain ⟨⟨third, fee2, s2⟩, run2, rest⟩ := rest
        have inv2 := openLayer_exposure _ 2 s1 inv1 (third, fee2, s2) run2
        cases third with
        | none => simp only [mem_support_pure_iff] at rest; subst out; exact inv2
        | some l2 =>
          rw [mem_support_bind_iff] at rest
          obtain ⟨⟨fourth, fee3, s3⟩, run3, rest⟩ := rest
          have inv3 := openLayer_exposure _ 3 s2 inv2 (fourth, fee3, s3) run3
          cases fourth with
          | none => simp only [mem_support_pure_iff] at rest; subst out; exact inv3
          | some l3 =>
            simp only [mem_support_bind_iff, mem_support_pure_iff] at rest
            obtain ⟨seen, exposed, rfl⟩ := rest
            exact inv3.expose exposed (bgsOpens_paired _) (bgsOpens_bgsTop _) (bgsOpens_wotsClosed _)

theorem liftBlind_support {α : Type} (p : OracleComp (BlindCore.Blind Address) α)
    (out : α) (run : out ∈ support (liftBlind p)) : out ∈ support p := by
  induction p using OracleComp.inductionOn with
  | pure x =>
    simpa only [liftBlind, simulateQ_pure, mem_support_pure_iff] using run
  | query_bind q k ih =>
    simp only [liftBlind, simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at run
    obtain ⟨reply, _, tail⟩ := run
    rw [mem_support_bind_iff]
    exact ⟨reply, by simp, ih reply tail⟩

theorem blindStep_exposure (hi : SecBlindGame.HighTable Address) (q : GameSpec.Domain)
    (s : BlindGameState) (inv : ExposureInvariant s.circuit.seen)
    (out : Option (GameSpec.Range q) × BlindGameState)
    (run : out ∈ support ((blindStep tgt) hi q s)) : ExposureInvariant out.2.circuit.seen := by
  rcases q with (⟨coin | hash⟩ | msg)
  · simp only [blindStep, mem_support_bind_iff, mem_support_pure_iff] at run
    obtain ⟨_, _, rfl⟩ := run; exact inv
  · by_cases room : s.remaining = 0
    · simp only [blindStep, room, if_true, mem_support_pure_iff] at run
      subst out; exact inv
    · by_cases tag : tagOf hash = 3
      · simp only [blindStep, room, if_false, tag, if_true, mem_support_bind_iff,
          mem_support_pure_iff] at run
        obtain ⟨_, _, rfl⟩ := run; exact inv
      · simp only [blindStep, room, tag, if_false, mem_support_bind_iff,
          mem_support_pure_iff] at run
        obtain ⟨response, requested, rfl⟩ := run
        exact inv.request hi hash s.circuit response (liftBlind_support _ _ requested)
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [blindStep, cap, if_true, mem_support_pure_iff] at run
      subst out; exact inv
    · simp only [blindStep, cap, if_false, mem_support_bind_iff] at run
      obtain ⟨row, _, ⟨reply, cost, circuit⟩, signed, tail⟩ := run
      have opened := openSign_exposure row s.circuit inv (reply, cost, circuit) (liftBlind_support _ _ signed)
      by_cases expensive : cost > s.remaining
      · simp only [expensive, if_true, mem_support_pure_iff] at tail; subst out; exact opened
      · simp only [expensive, if_false, mem_support_pure_iff] at tail; subst out; exact opened

theorem blindRun_exposure {α : Type} (hi : SecBlindGame.HighTable Address)
    (p : OracleComp GameSpec α) (s : BlindGameState) (inv : ExposureInvariant s.circuit.seen)
    (out : Option α × BlindGameState) (run : out ∈ support ((blindRun tgt) hi p s)) :
    ExposureInvariant out.2.circuit.seen := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp only [blindRun, construct_pure, mem_support_pure_iff] at run
    subst out; exact inv
  | query_bind q k ih =>
    simp only [blindRun, construct_query_bind, mem_support_bind_iff] at run
    obtain ⟨⟨answer, next⟩, step, rest⟩ := run
    have preserved := blindStep_exposure hi q s inv (answer, next) step
    cases answer with
    | none => simp only [mem_support_pure_iff] at rest; subst out; exact preserved
    | some x => exact ih x next preserved rest

theorem blindGame_exposure (hi : SecBlindGame.HighTable Address) (a : F5Adversary) (Q : Nat)
    (out : Option GameOutput × BlindGameState) (run : out ∈ support (blindGame hi a Q)) :
    ExposureInvariant out.2.circuit.seen ∧ ClosedExposure out.2.circuit.seen := by
  simp only [blindGame, mem_support_bind_iff] at run
  obtain ⟨v, _, rest⟩ := run
  have preserved := blindRun_exposure hi _ _ (startSeen_exposure v.1 v.2.1 v.2.2) out rest
  exact ⟨preserved, closedExposure_of_invariants preserved.2.1 preserved.2.2⟩

/-! ### Logged Signing Attempts & WOTS Prefix Non-Collision -/

def LoggedAttempts (ts : SecAdvance.State) (log : GameLog) : Prop :=
  ∀ m r, ts.signed m = some r → ∃ e ∈ log, e.1 = m

theorem signFrom_logged (ts : SecCoverage.TapeState) (log : GameLog)
    (prior : LoggedAttempts ts.1 log) (m : Message) (reply : Option (Bytes SIG_BYTES))
    (out : Row × SecCoverage.TapeState) (run : out ∈ support ((SecAdvance.signFrom tgt) ts.1 m ts.2)) :
    LoggedAttempts out.2.1 (⟨m, reply⟩ :: log) := by
  have preserved (state : SecAdvance.State) (same : ∀ n ≠ m, state.signed n = ts.1.signed n) :
      LoggedAttempts state (⟨m, reply⟩ :: log) := by
    intro n r assigned
    by_cases eq : n = m
    · subst n; exact ⟨_, List.mem_cons_self .., rfl⟩
    · obtain ⟨entry, member, name⟩ := prior n r ((same n eq).symm.trans assigned)
      exact ⟨entry, List.mem_cons_of_mem _ member, name⟩
  cases assigned : ts.1.signed m with
  | some row =>
    simp only [SecAdvance.signFrom, assigned, mem_support_pure_iff] at run
    subst out; exact preserved ts.1 (fun _ _ => rfl)
  | none =>
    have installed (row : Row) : LoggedAttempts ((SecAdvance.install tgt) ts.1 m row) (⟨m, reply⟩ :: log) :=
      preserved _ (fun n ne => Function.update_of_ne ne _ _)
    cases tape : ts.2 with
    | nil =>
      simp only [SecAdvance.signFrom, assigned, tape, support_map] at run
      obtain ⟨row, _, rfl⟩ := run
      exact installed ((SecAdvance.effective tgt) ts.1 m row)
    | cons row rest =>
      simp only [SecAdvance.signFrom, assigned, tape, mem_support_pure_iff] at run
      subst out
      exact installed ((SecAdvance.effective tgt) ts.1 m row)

theorem observeLeft_support {α : Type} (g : BlindCore.Table Address)
    (history : List HMsgDecoded) (seen : BindingState) (ts : SecCoverage.TapeState)
    (q : SecAdvance.TapeSpec.Domain) (f : SecAdvance.TapeSpec.Range q → α)
    (out : TapeObservation (α × BindingState))
    (run : out ∈ support ((tapeObserve tgt) history
      (tapeBlindRun g (f <$> (liftM (BlindGameSpec.query (.inl q)) : OracleComp BlindGameSpec _)) seen) ts)) :
    ∃ step ∈ support ((SecCoverage.step tgt) q ts),
      out.coverage.value.1 = f step.1 ∧ out.coverage.state = step.2 := by
  rw [tapeBlindRun_map, tapeBlindRun_left, tapeObserve_map_value, tapeObserve_map_value,
    observe_tapeQuery] at run
  simp only [Functor.map_map, support_map] at run
  obtain ⟨step, ran, rfl⟩ := run
  exact ⟨step, ran, rfl, rfl⟩

theorem observeLift_support {α β : Type} (g : BlindCore.Table Address)
    (history : List HMsgDecoded) (seen : BindingState) (ts : SecCoverage.TapeState)
    (p : OracleComp (BlindCore.Blind Address) α) (f : α → β)
    (out : TapeObservation (β × BindingState))
    (run : out ∈ support ((tapeObserve tgt) history (tapeBlindRun g (f <$> liftBlind p) seen) ts)) :
    ∃ x, out.coverage.value.1 = f x ∧ out.coverage.state = ts := by
  rw [tapeBlindRun_map, tapeBlindRun_liftBlind, tapeObserve_map_value, tapeObserve_coins] at run
  simp only [Functor.map_map, support_map] at run
  obtain ⟨step, _, rfl⟩ := run
  exact ⟨step.1, rfl, rfl⟩

set_option backward.isDefEq.respectTransparency true in
theorem observed_blindStep_logged (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (history : List HMsgDecoded) (q : GameSpec.Domain)
    (s : BlindGameState) (seen : BindingState) (ts : SecCoverage.TapeState)
    (prior : LoggedAttempts ts.1 s.log)
    (out : TapeObservation ((Option (GameSpec.Range q) × BlindGameState) × BindingState))
    (run : out ∈ support ((tapeObserve tgt) history (tapeBlindRun g ((blindStep tgt) hi q s) seen) ts))
    (returned : out.coverage.value.1.1.isSome = true) :
    LoggedAttempts out.coverage.state.1 out.coverage.value.1.2.log := by
  rcases q with (⟨coin | q⟩ | msg)
  · let f := fun x : World.Range (.inl coin) => (some x, s)
    obtain ⟨step, ran, value, state⟩ := observeLeft_support g history seen ts (.inl (.inl coin)) f out
      (by rw [map_eq_pure_bind]; exact run)
    change step ∈ support ((fun x => (x, ts)) <$> query (spec := unifSpec) coin) at ran
    rw [support_map] at ran
    obtain ⟨x, _, rfl⟩ := ran
    rw [value, state]; exact prior
  · by_cases room : s.remaining = 0
    · simp only [blindStep, room, if_true, tapeBlindRun_pure, tapeObserve_pure, mem_support_pure_iff] at run
      subst out; cases returned
    let next : BlindGameState := {s with remaining := s.remaining - 1, trace := q :: s.trace}
    by_cases tag : tagOf q = 3
    · let f := fun x : BitVec 256 => (some x, next)
      obtain ⟨step, ran, value, state⟩ := observeLeft_support g history seen ts (.inl (.inr q)) f out (by
        rw [map_eq_pure_bind]; simp only [blindStep, room, tag, if_false, if_true] at run; exact run)
      change step ∈ support ((fun z : BitVec 256 × SecAdvance.State => (z.1, z.2, ts.2)) <$>
        SecAdvance.raw q ts.1) at ran
      rw [support_map] at ran
      obtain ⟨raw, ran, rfl⟩ := ran
      rw [value, state]
      intro m r signed
      exact prior m r ((raw_keeps_signed ts.1 q raw ran).symm ▸ signed)
    · let f := fun x : BitVec 256 × SecBlindGame.State Address =>
        (some x.1, {next with circuit := x.2})
      obtain ⟨x, value, state⟩ := observeLift_support g history seen ts
        (SecBlindGame.request decode hi q s.circuit) f out
        (by simpa only [blindStep, room, tag, if_false, f, next, map_eq_pure_bind] using run)
      rw [value, state]; exact prior
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [blindStep, cap, if_true, tapeBlindRun_pure, tapeObserve_pure, mem_support_pure_iff] at run
      subst out; cases returned
    simp only [blindStep, cap, if_false, tapeBlindRun_bind] at run
    rw [tapeObserve_bind, mem_support_bind_iff] at run
    obtain ⟨head, headRun, tailRun⟩ := run
    have headMapped : id <$> (liftM (BlindGameSpec.query (.inl (.inr msg))) :
        OracleComp BlindGameSpec Row) = liftM (BlindGameSpec.query (.inl (.inr msg))) := id_map' _
    obtain ⟨step, stepped, headValue, headState⟩ :=
      observeLeft_support g history seen ts (.inr msg) id head (by rw [headMapped]; exact headRun)
    rw [support_map] at tailRun
    obtain ⟨tail, tailRun, rfl⟩ := tailRun
    let f : Option (Bytes SIG_BYTES) × Nat × SecBlindGame.State Address →
        Option (GameSpec.Range (.inr msg)) × BlindGameState := fun x =>
      if x.2.1 > s.remaining then (none, {s with circuit := x.2.2})
      else
        let next : BlindGameState := {s with
          circuit := x.2.2
          remaining := s.remaining - x.2.1
          log := ⟨msg, x.1⟩ :: s.log}
        (some x.1, next)
    obtain ⟨⟨reply, cost, circuit⟩, tailValue, tailState⟩ :=
      observeLift_support g history head.coverage.value.2 head.coverage.state
        ((openSign tgt) head.coverage.value.1 s.circuit) f tail (by
          simp only [map_eq_pure_bind, tapeBlindRun_bind, f, apply_ite]
          simpa only [apply_ite, ite_apply, tapeBlindRun_pure] using tailRun)
    change tail.coverage.value.1.1.isSome = true at returned
    rw [tailValue] at returned
    by_cases expensive : s.remaining < cost
    · simp only [f, expensive, if_true, Option.isSome_none, Bool.false_eq_true] at returned
    · change LoggedAttempts tail.coverage.state.1 tail.coverage.value.1.2.log
      rw [tailState, headState, tailValue]
      simp only [f, expensive, if_false]
      exact signFrom_logged ts s.log prior msg reply step stepped

theorem observed_blindRun_logged {α : Type} (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (history : List HMsgDecoded) (p : OracleComp GameSpec α)
    (s : BlindGameState) (seen : BindingState) (ts : SecCoverage.TapeState)
    (prior : LoggedAttempts ts.1 s.log) (out : TapeObservation ((Option α × BlindGameState) × BindingState))
    (run : out ∈ support ((tapeObserve tgt) history (tapeBlindRun g ((blindRun tgt) hi p s) seen) ts))
    (returned : out.coverage.value.1.1.isSome = true) :
    LoggedAttempts out.coverage.state.1 out.coverage.value.1.2.log := by
  induction p using OracleComp.inductionOn generalizing s seen ts out with
  | pure x =>
    simp only [blindRun, construct_pure, tapeBlindRun_pure, tapeObserve_pure, mem_support_pure_iff] at run
    subst out; exact prior
  | query_bind q k ih =>
    simp only [blindRun, construct_query_bind, tapeBlindRun_bind] at run
    rw [tapeObserve_bind, mem_support_bind_iff] at run
    obtain ⟨step, stepRan, ran⟩ := run
    rw [support_map] at ran
    obtain ⟨tail, tailRan, rfl⟩ := ran
    cases answer : step.coverage.value.1.1 with
    | none =>
      simp only [answer, tapeBlindRun_pure, tapeObserve_pure, mem_support_pure_iff] at tailRan
      subst tail; cases returned
    | some x =>
      simp only [answer] at tailRan
      have stepLogged := observed_blindStep_logged g hi history q s seen ts prior step stepRan
        (by rw [answer]; rfl)
      exact ih x step.coverage.value.1.2 step.coverage.value.2 step.coverage.state
        stepLogged tail tailRan returned

theorem observed_blindGame_logged (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (history : List HMsgDecoded) (a : F5Adversary) (Q : Nat)
    (tape : List Row) (out : ObservedGame) (htgt : tgt = tableTgt g)
    (run : out ∈ support ((tapeObserve tgt) history (tapeBlindGame g hi a Q) (SecAdvance.initial, tape)))
    (returned : out.coverage.value.1.1.isSome = true) :
    LoggedAttempts out.coverage.state.1 out.coverage.value.1.2.log := by
  simp only [tapeBlindGame, blindGame, tapeBlindRun_bind] at run
  rw [tapeObserve_bind, mem_support_bind_iff] at run
  obtain ⟨head, headRan, tailRan⟩ := run
  rw [tapeBlindRun_liftBlind, tapeObserve_coins, support_map, startReveals_monitor] at headRan
  obtain ⟨v, hv, rfl⟩ := headRan
  rw [mem_support_pure_iff] at hv
  subst hv
  rw [support_map] at tailRan
  obtain ⟨tail, ran, rfl⟩ := tailRan
  rw [tgtOfNodes_table, ← htgt] at ran
  apply observed_blindRun_logged g hi history _ _ _ _ _ tail ran returned
  intro m r cached; cases cached

theorem wotsCollision_impossible_on_grind_prefix
    (h : Hash) (l : Fin 4) (lf : Nat) (tree : BitVec 64) (canonical : BitVec 256) (target : Nat) (j : Nat)
    (within : ∀ c, findWotsCtrF h l lf tree canonical target = some c → j ≤ c) :
    ¬ WotsCollision h l lf tree canonical target (reqWotsDigest l.val lf j tree canonical) := by
  rintro ⟨c, stop, distinct, collision⟩
  have lt : j < c := by
    have le := within c stop
    by_contra hn
    have same : j = c := by omega
    exact distinct (by rw [same])
  let accept := fun c => wotsAcceptAns l (h (reqWotsDigest l.val lf c tree canonical)) target
  have halt : findCtrAux accept (htGm l + 1) 0 = some c := stop
  obtain ⟨_, _, passed, failed⟩ := findCtrAux_some accept _ _ _ halt
  have earlier := failed j (Nat.zero_le _) lt
  have same : accept j = accept c :=
    congrArg (fun n : Node => wotsAcceptC l n.1 n.2 target) collision
  rw [same, passed] at earlier
  cases earlier

end ShrincsGolfCandidate.F5_2871.SecFinish
