import ShrincsGolfCandidate.F5_2871.SaltPrefix
import ShrincsGolfCandidate.F5_2871.SecFinishBase
import ShrincsGolfCandidate.F5_2871.SecCarrySites

/-!
# F5_2871 Blind-Game Machinery (`PairedExposed`, `bgsOpens`, `openSign`, `blindGame`, `tapeObserve`)

Derived from submission ecf9306b's file of the same name (Apache 2.0). Changed for the dense layer labels: in the
proof of `signLayer_at`, the `none` branch `rfl` becomes
`exact (rfl : (none : Option (HtLayerSig l × BitVec 256)) = none)`, so the kernel reduces both `none >>= _` sides to
`none` instead of first comparing the two continuations (with the ranking decoder that comparison reduces
`extractDigitC` on an opaque hash and overflows the kernel's stack). No statement changed.
-/

namespace ShrincsGolfCandidate.F5_2871.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec Wire SecCodec BgsCode Digits
open SecAdvance (Row Active digestQuery install_cache programmedAnswer)
open SecPlantedTransfer Extraction BgsCover
open SecBlindGame (Address Frame address guardAt ownerAt edgeAt topAt chainAt xmssAt queryTree
  BindingReady wideOutput outputForm)
open SecPlanting (Circuit Words structuredQueries)
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512
set_option linter.constructorNameAsVariable false

-- gate target of the signer's walk (fixed by the key and the tree answers)
variable {tgt : Nat → Nat}

/-! ### Paired Exposure & Narrow-Output Frame Disjointness -/

/-- Every input of a narrow-output frame (`kind ∈ {5, 7, 8}`) has the same exposure status. -/
def PairedExposed (seen : BlindCore.Record Address) : Prop :=
  ∀ q f, decode q = some f → wideOutput q = false →
    ∀ a ∈ f.inputs, ∀ b ∈ f.inputs, seen a.1 = none ↔ seen b.1 = none

theorem pairedExposed_empty : PairedExposed (fun _ => none) := by
  intro _ _ _ _ _ _ _ _
  rfl

theorem wotsArity (l : Fin 4) : 1 < htL l := by
  fin_cases l <;> decide

open private decodeFrame_some publicLayout layoutAt Layout.frame Layout.arity Layout.parent slot
  from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem narrowInputs_distinct {q : Query} {f : Frame Address}
    (decoded : decode q = some f) (narrow : wideOutput q = false) :
    ∃ a ∈ f.inputs, ∃ b ∈ f.inputs, a.1 ≠ b.1 := by
  obtain ⟨lay, layout, _, rfl⟩ := decodeFrame_some (decode_iff.mp decoded).1
  have pair (a b : Fin (Layout.arity lay)) (distinct : Layout.parent lay a ≠ Layout.parent lay b) :
      ∃ x ∈ (Layout.frame lay q).inputs, ∃ y ∈ (Layout.frame lay q).inputs, x.1 ≠ y.1 := by
    unfold Layout.frame
    exact ⟨_, List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩,
      _, List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩, distinct⟩
  unfold publicLayout layoutAt at layout
  split at layout
  · cases layout
  dsimp only at layout
  split at layout
  · have kind : kindOf q = 1 := by assumption
    simp [wideOutput, kind] at narrow
  · have kind : kindOf q = 2 := by assumption
    simp [wideOutput, kind] at narrow
  · have kind : kindOf q = 3 := by assumption
    simp [wideOutput, kind] at narrow
  · have kind : kindOf q = 4 := by assumption
    simp [wideOutput, kind] at narrow
  · split at layout
    · cases layout
      exact pair 0 1 (SecBlindGame.top_children_distinct 4 _ _)
    · split at layout
      · cases layout
        exact pair 0 1 (SecBlindGame.top_children_distinct _ _ _)
      · cases layout
  · have kind : kindOf q = 6 := by assumption
    simp [wideOutput, kind] at narrow
  · split at layout
    · rename_i bound
      let l : Fin 4 := ⟨slot q 8 4, bound⟩
      have size : 1 < htL l := wotsArity l
      cases layout
      exact pair ⟨0, Nat.zero_lt_of_lt size⟩ ⟨1, size⟩
        (SecBlindGame.chain_first_two_distinct _ _ _ _)
    · cases layout
  · split at layout
    · cases layout
      exact pair 0 1 (SecBlindGame.xmss_children_distinct _ _ _ _)
    · cases layout
  · cases layout

theorem PairedExposed.ready {seen : BlindCore.Record Address} (paired : PairedExposed seen)
    {q : Query} {f : Frame Address} (decoded : decode q = some f) : BindingReady q seen f := by
  cases wide : wideOutput q
  · obtain ⟨a, ha, b, hb, distinct⟩ := narrowInputs_distinct decoded wide
    exact BindingReady.of_symmetric wide ha hb distinct
      (fun p hp => ⟨paired q f decoded wide p hp a ha, paired q f decoded wide p hp b hb⟩)
  · exact SecBlindGame.decodeFrame_wide_ready seen (decode_iff.mp decoded).1 wide

theorem request_risk_of_paired (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (q : Query) (s : SecBlindGame.State Address) (paired : PairedExposed s.seen)
    (out : (BitVec 256 × SecBlindGame.State Address) × Nat)
    (run : out ∈ support (BlindCore.billed g (SecBlindGame.request decode hi q s))) :
    BlindCore.invoice out ≤ Security.bindingRate q := by
  apply SecBlindGame.request_risk decode g hi q s out _ (fun _ hd => paired.ready hd) run
  cases hd : decode q with
  | none => simp
  | some f => exact fun _ => (decoded_public hd).1

open private decodeFrame_some publicLayout layoutAt Layout.frame Layout.parent slot
  from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem root_not_narrow_input {q : Query} {f : Frame Address}
    (decoded : decode q = some f) (narrow : wideOutput q = false)
    (p : Address × BlindCore.Label) (mem : p ∈ f.inputs) : p.1 ≠ keygenRoot := by
  obtain ⟨lay, layout, _, rfl⟩ := decodeFrame_some (decode_iff.mp decoded).1
  simp only [Layout.frame, List.mem_map] at mem
  obtain ⟨i, _, rfl⟩ := mem
  change Layout.parent lay i ≠ keygenRoot
  have kindRoot : headerField keygenRoot 2 6 = 8 := by decide
  have layerRoot : headerField keygenRoot 8 4 = 3 := by decide
  have heightRoot : headerField keygenRoot 12 4 = 8 := by decide
  unfold publicLayout layoutAt at layout
  split at layout
  · cases layout
  dsimp only at layout
  split at layout
  · have kind : kindOf q = 1 := by assumption
    simp [wideOutput, kind] at narrow
  · have kind : kindOf q = 2 := by assumption
    simp [wideOutput, kind] at narrow
  · have kind : kindOf q = 3 := by assumption
    simp [wideOutput, kind] at narrow
  · have kind : kindOf q = 4 := by assumption
    simp [wideOutput, kind] at narrow
  · split at layout
    · cases layout
      intro eq
      have same := (congrArg (fun d => headerField d 2 6) eq).trans kindRoot
      have depth : 0 ≠ rowDepth 0 := by decide
      simp [topAt, ownerAt, depth, field_at, w0BgsMerge, BitVec.toNat_ofNat] at same
      omega
    · split at layout
      · cases layout
        intro eq
        have same := (congrArg (fun d => headerField d 2 6) eq).trans kindRoot
        simp only [topAt] at same
        split at same
        · have depth : 0 ≠ rowDepth 0 := by decide
          simp [ownerAt, depth, field_at, w0BgsMerge, BitVec.toNat_ofNat] at same
          omega
        · simp [field_at, w0BgsTopMerge, BitVec.toNat_ofNat] at same
          split_ifs at same <;> omega
      · cases layout
  · have kind : kindOf q = 6 := by assumption
    simp [wideOutput, kind] at narrow
  · split at layout
    · cases layout
      intro eq
      have same := (congrArg (fun d => headerField d 2 6) eq).trans kindRoot
      simp only [chainAt] at same
      split at same <;>
        (simp [field_at, w0PrfWots, w0WotsStep, BitVec.toNat_ofNat] at same; omega)
    · cases layout
  · split at layout
    · rename_i valid
      cases layout
      intro eq
      dsimp only at eq
      unfold xmssAt at eq
      split at eq
      · have same := (congrArg (fun d => headerField d 2 6) eq).trans kindRoot
        simp [field_at, w0WotsCompress, BitVec.toNat_ofNat] at same
        omega
      · have layer := (congrArg (fun d => headerField d 8 4) eq).trans layerRoot
        have height := (congrArg (fun d => headerField d 12 4) eq).trans heightRoot
        have a : slot q 8 4 < 16 := Nat.mod_lt _ (by decide)
        have b : slot q 12 4 < 16 := Nat.mod_lt _ (by decide)
        simp only [field_at, w0XmssNode, BitVec.toNat_ofNat] at layer height
        have lower : slot q 8 4 = 3 := by omega
        have upper : slot q 12 4 ≤ 8 := by
          rw [SecBlindGame.ValidXmssMerge, lower, dif_pos (by decide)] at valid
          exact valid.2.1
        omega
    · cases layout
  · cases layout

theorem pairedExposed_keygen (g : BlindCore.Table Address) :
    PairedExposed (Function.update (fun _ => none) keygenRoot (some (g keygenRoot))) := by
  intro q f decoded narrow a ha b hb
  simp only [Function.update_of_ne (root_not_narrow_input decoded narrow a ha),
    Function.update_of_ne (root_not_narrow_input decoded narrow b hb)]

/-- A request may disclose its output. For the paired invariant, it suffices
    that every newly disclosed output lies outside all narrow input lists. -/
def ClosedExposure (seen : BlindCore.Record Address) : Prop :=
  ∀ q f, decode q = some f → (∀ p ∈ f.inputs, SecBlindGame.Visible seen p) →
    ∀ r frame, decode r = some frame → wideOutput r = false →
      ∀ p ∈ frame.inputs, p.1 = f.site → seen f.site ≠ none

theorem PairedExposed.request {s : SecBlindGame.State Address} (paired : PairedExposed s.seen)
    (closed : ClosedExposure s.seen) (hi : SecBlindGame.HighTable Address) (q : Query)
    (out : BitVec 256 × SecBlindGame.State Address)
    (run : out ∈ support (SecBlindGame.request decode hi q s)) : PairedExposed out.2.seen := by
  intro r frame hframe narrow a ha b hb
  have same {p : Address × BlindCore.Label} (hp : p ∈ frame.inputs) :
      out.2.seen p.1 = none ↔ s.seen p.1 = none := by
    open SecBlindGame in
    cases hc : s.cache q with
    | some y =>
      simp only [SecBlindGame.request, hc, mem_support_pure_iff] at run
      subst out
      rfl
    | none =>
      have residual (target : Option Address)
          (ran : out ∈ support (readResidual q target s)) :
          out.2.seen p.1 = none ↔ s.seen p.1 = none := by
        cases target <;> simp only [readResidual, mem_support_bind_iff, mem_support_pure_iff] at ran <;>
          obtain ⟨_, _, rfl⟩ := ran <;> rfl
      cases hd : decode q with
      | none => exact residual none (by simpa only [SecBlindGame.request, hc, hd] using run)
      | some f =>
        cases inspectResult : inspect s.seen f.inputs with
        | known =>
          simp only [SecBlindGame.request, hc, hd, inspectResult, mem_support_bind_iff,
            mem_support_pure_iff] at run
          obtain ⟨y, _, rfl⟩ := run
          change Function.update s.seen f.site (some y) p.1 = none ↔ _
          by_cases eq : p.1 = f.site
          · simpa only [eq, Function.update_self, reduceCtorEq, false_iff] using
              closed q f hd (inspect_seen inspectResult) r frame hframe narrow p hp eq
          · rw [Function.update_of_ne eq]
        | different =>
          exact residual (some f.site) (by simpa only [SecBlindGame.request, hc, hd, inspectResult] using run)
        | guess d x =>
          simp only [SecBlindGame.request, hc, hd, inspectResult, mem_support_bind_iff] at run
          obtain ⟨_, _, tail⟩ := run
          exact residual (some f.site) tail
  exact (same ha).trans ((paired r frame hframe narrow a ha b hb).trans (same hb).symm)

open private outputTarget from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem outputHit_same_width (g : BlindCore.Table Address) (q : Query) (d : Address)
    (x canon : BitVec 256) (planted : canon = g d) :
    Extraction.Agree q x canon ↔ SecBlindGame.OutputHit g q d x := by
  subst planted
  unfold Extraction.Agree SecBlindGame.OutputHit
  simp only [outputTarget, BlindCore.resolveTarget, BlindCore.Label.Hit]
  cases outputForm q <;>
    simp [BlindCore.Form.label, BlindCore.Label.Matches, eq_comm]

theorem clearAtWidth_request {g : BlindCore.Table Address} {hi : SecBlindGame.HighTable Address}
    {residual : Hash} {q canon : Query} {f fc : Frame Address}
    {s : SecBlindGame.State Address} {bad : Bool}
    (valid : SecBlindGame.Coherent decode g residual s)
    (decoded : decode q = some f) (canonical : decode canon = some fc) (same : f.site = fc.site)
    (matchCanon : fc.Matches g)
    (out : (BitVec 256 × SecBlindGame.State Address) × (BlindCore.Record Address × Bool))
    (run : out ∈ support ((simulateQ (BlindCore.fixedMonitor g residual)
      (SecBlindGame.request decode hi q s)).run (s.seen, bad))) (clear : out.2.2 = false) :
    Extraction.Clear (SecBlindGame.reference decode g hi residual) [(q, canon)] := by
  classical
  intro p hp eq
  rw [List.mem_singleton] at hp
  subst p
  have label : SecBlindGame.reference decode g hi residual canon = g f.site := by
    simp only [SecBlindGame.reference, canonical, if_pos matchCanon, same]
  have hit := (outputHit_same_width g q f.site _ _ label).mp eq
  exact (SecBlindGame.request_no_collision decode g hi residual q canon s bad valid f decoded
    (fun matchQuery => SecBlindGame.decodeFrame_unique g q canon f fc
      (decode_iff.mp decoded).1 (decode_iff.mp canonical).1 same matchQuery matchCanon)
    out run clear hit).1

theorem DigestMemo.signedHash {sk : SecretKey} {memo : QueryCache HashSpec}
    {state : SecAdvance.State} (inv : DigestMemo sk memo state)
    (ordinary : Hash) (E : Finset Query) (words : Words E) :
    digestHash sk ordinary (SecTransfer.extend E memo words) =
      signedHash (digestHash sk ordinary (SecTransfer.extend E ∅ words)) sk state := by
  classical
  funext q
  by_cases tag : tagOf q = 3
  · have region : DigestRegion sk q := Or.inl tag
    rw [digestHash, if_pos region, SecPlantedTransfer.signedHash, if_pos tag, digestHash, if_pos region]
    simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, inv.digest q tag]
  · by_cases addr : ∃ m, reqPrfMsg (skPrfOf sk) m = q
    · have region : DigestRegion sk q := Or.inr addr
      rw [digestHash, if_pos region, SecPlantedTransfer.signedHash, if_neg tag, dif_pos addr,
        digestHash, if_pos region]
      have prf : memo q = (state.signed (Classical.choose addr)).map Prod.fst := by
        conv_lhs => rw [← Classical.choose_spec addr]
        exact inv.prf _
      simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, prf]
    · have outside : ¬ DigestRegion sk q := fun reg => reg.elim tag addr
      rw [signedHash_outside _ _ _ _ outside]
      simp only [digestHash, if_neg outside]

theorem extend_completion (E : Finset Query) (memo : QueryCache HashSpec) (words : Words E)
    (inside : ∀ q, q ∉ E → memo q = none) :
    SecTransfer.extend E ∅ (fun q : E => SecTransfer.extend E memo words q.val) =
      SecTransfer.extend E memo words := by
  classical
  funext q
  by_cases mem : q ∈ E
  · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_pos mem]
  · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_neg mem, inside q mem]

/-! ### BGS & Hypertree Signing Receipt Sites -/

def bgsTopSite0 (d : HMsgDecoded) : Address :=
  topAt 5 (d.uInit.val ^^^ 1) (bgsTree d)

def bgsTopSite (d : HMsgDecoded) (k : Fin 4) : Address :=
  topAt (4 - k.val) ((d.uInit.val / 2 ^ (k.val + 1)) ^^^ 1) (bgsTree d)

def bgsEdgeSite0 (d : HMsgDecoded) (dep : Fin 4) : Address :=
  let k := 3 - dep.val
  let sibIdx := ((d.edges11 ⟨0, by decide⟩).val / 2 ^ k) ^^^ 1
  edgeAt 0 d.uInit.val dep.val sibIdx (rowCap 0 dep.val - r0Digit d.rk0 dep) (bgsTree d)

def bgsEdgeSiteHi (d : HMsgDecoded) (r : Fin 4) (dep : Fin 4) : Address :=
  let ri := r.val + 1
  let ow := (bgsOwner d ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
  let lf := (d.edges11 ⟨ri, by omega⟩).val
  let k := 3 - dep.val
  let sibIdx := (lf / 2 ^ k) ^^^ 1
  edgeAt ri ow dep.val sibIdx (rowCap ri dep.val - rglDigit (d.rkGL ⟨r.val, by omega⟩) dep) (bgsTree d)

def bgsGuardSite5 (d : HMsgDecoded) : Address :=
  guardAt 5 (bgsOwner d ⟨5, by decide⟩).addr (d.edges11 ⟨5, by decide⟩).val
    (capListG 4 - rgDigit d.rkG5 ⟨4, by decide⟩) (bgsTree d)

def bgsEdgeSite5 (d : HMsgDecoded) (dep : Fin 4) : Address :=
  let ow := (bgsOwner d ⟨5, by decide⟩).addr
  let lf := (d.edges11 ⟨5, by decide⟩).val
  let k := 3 - dep.val
  let sibIdx := (lf / 2 ^ k) ^^^ 1
  edgeAt 5 ow dep.val sibIdx (capListG dep.val - rgDigit d.rkG5 ⟨dep.val, by omega⟩) (bgsTree d)

def bgsEdgeSiteLo (d : HMsgDecoded) (r : Fin 5) (dep : Fin 4) : Address :=
  let ri := r.val + 6
  let ow := (bgsOwner d ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
  let lf := (d.edges11 ⟨ri, by omega⟩).val
  let k := 3 - dep.val
  let sibIdx := (lf / 2 ^ k) ^^^ 1
  edgeAt ri ow dep.val sibIdx (rowCap ri dep.val - rglDigit (d.rkGL ⟨4 + r.val, by omega⟩) dep) (bgsTree d)

def bgsGuardSite11 (d : HMsgDecoded) : Address :=
  guardAt 11 (bgsOwner d ⟨11, by decide⟩).addr d.edge11.val
    (capListL 3 - rlDigit d.rkL ⟨3, by decide⟩) (bgsTree d)

def bgsEdgeSiteL (d : HMsgDecoded) (dep : Fin 3) : Address :=
  let ow := (bgsOwner d ⟨11, by decide⟩).addr
  let lf := d.edge11.val
  let k := 2 - dep.val
  let sibIdx := (lf / 2 ^ k) ^^^ 1
  edgeAt 11 ow dep.val sibIdx (capListL dep.val - rlDigit d.rkL ⟨dep.val, by omega⟩) (bgsTree d)

theorem sibling_lt_pow {index height k : Nat} (valid : index < 2 ^ height)
    (level : k < height) : (index / 2 ^ k) ^^^ 1 < 2 ^ (height - k) := by
  have child : index / 2 ^ k < 2 ^ (height - k) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rwa [← pow_add, Nat.sub_add_cancel level.le]
  exact Nat.xor_lt_two_pow child (Nat.one_lt_two_pow (by omega))

theorem bgsOwner_addr_lt (d : HMsgDecoded) (ri : Fin BGS_ROUNDS) : (bgsOwner d ri).addr < 256 :=
  (bgsOwner d ri).addr_lt

theorem bgsSignTop0_at (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (base : Words E) (d : HMsgDecoded) :
    let h := seededReference E all sk seeds rows base
    let g := labels (lowHalf seeds) rows
    bgsSignUPath0F h (skSeedOf sk) (bgsTree d) d.uInit.val = loNodeC (g (bgsTopSite0 d)) := by
  intro h g
  have hlt : d.uInit.val ^^^ 1 < 32 :=
    Nat.xor_lt_two_pow d.uInit.isLt (by decide : 1 < 2 ^ 5)
  exact bgsTopLeafC_planted E all sk seeds rows base (bgsTree d) (d.uInit.val ^^^ 1) hlt

theorem bgsSignTop_at (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (base : Words E) (d : HMsgDecoded) :
    let h := seededReference E all sk seeds rows base
    let g := labels (lowHalf seeds) rows
    bgsSignUPathF h (skSeedOf sk) (bgsTree d) d.uInit.val = fun k => nodeAtM g (bgsTopSite d k) := by
  intro h g
  funext k
  have bound : (d.uInit.val / 2 ^ (k.val + 1)) ^^^ 1 < 2 ^ (4 - k.val) := by
    have h5 : 5 - (k.val + 1) = 4 - k.val := by omega
    rw [← h5]
    exact sibling_lt_pow d.uInit.isLt (by omega)
  exact bgsTopNodeM_planted E all sk seeds rows base (bgsTree d) k.val _ (by omega) bound

private theorem bgsSignRoundGL4_at (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (base : Words E)
    (tree : BitVec 64) (ri ow lf : Nat) (hri : ri < 11) (ho : ow < 256) (hlf : lf < 16)
    (digs : Fin 4 → Nat) (dep : Fin 4) :
    let h := seededReference E all sk seeds rows base
    let g := labels (lowHalf seeds) rows
    let k := 3 - dep.val
    let sibIdx := (lf / 2 ^ k) ^^^ 1
    bgsSignRoundGL4F h (skSeedOf sk) tree ri ow lf digs
      (fun x => bgsRoundRootC h (skSeedOf sk) tree (10 - ri) ((ow % 16) * 16 + x)) dep =
      loNodeC (g (edgeAt ri ow dep.val sibIdx (rowCap ri dep.val - digs dep) tree)) := by
  intro h g k sibIdx
  have hne11 : ri ≠ 11 := by omega
  have hD : rowDepth ri = 4 := if_neg hne11
  have hsub : 4 - k = dep.val + 1 := by dsimp [k]; omega
  have hsib : sibIdx < 2 ^ (4 - k) := sibling_lt_pow hlf (by dsimp [k]; omega)
  have hsib32 : sibIdx < 32 := hsib.trans_le
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 - k ≤ 4)).trans (by decide))
  have hd : dep.val < rowDepth ri := by rw [hD]; exact dep.isLt
  have hcap := (rowCap_bounds ri dep.val hd).2
  have hnext : ∀ i < 2 ^ rowDepth ri, ri < 11 →
      bgsRoundRootC h (skSeedOf sk) tree (10 - ri) ((ow % 16) * 16 + i) =
        loNodeC (g (ownerAt (ri + 1) ((ow % 16) * 16 + i) 0 0 tree)) := by
    intro i hi _
    have hi16 : i < 16 := by rw [hD] at hi; exact hi
    have hch : (ow % 16) * 16 + i < 256 := by have := Nat.mod_lt ow (by decide : 0 < 16); omega
    have h11 : 11 - (10 - ri) = ri + 1 := by omega
    simpa only [h11] using bgsRoundRootC_planted E all sk seeds rows base tree (10 - ri) _ (by omega) hch
  have hsrc : bgsSubtreeF h (skSeedOf sk) tree ri ow
      (fun x => bgsRoundRootC h (skSeedOf sk) tree (10 - ri) ((ow % 16) * 16 + x)) k sibIdx =
      loNodeC (g (ownerAt ri ow (dep.val + 1) sibIdx tree)) := by
    have hst := bgsSubtree_planted E all sk seeds rows base ri ow tree (by omega) ho _ hnext
      (fun h => (hne11 h).elim) k sibIdx (by rw [hD]; dsimp [k]; omega) (by rw [hD]; exact hsib)
    simpa only [hD, hsub] using hst
  exact edge_planted E all sk seeds rows base ri ow dep.val sibIdx tree (by omega) ho hd hsib32
    _ hsrc (rowCap ri dep.val - digs dep) (by omega)

theorem bgsSign0_at (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (base : Words E) (d : HMsgDecoded) :
    let h := seededReference E all sk seeds rows base
    let g := labels (lowHalf seeds) rows
    honestBgs0 h (skSeedOf sk) d = fun dep => loNodeC (g (bgsEdgeSite0 d dep)) := by
  intro h g; funext dep
  exact bgsSignRoundGL4_at E all sk seeds rows base (bgsTree d) 0 d.uInit.val
    (d.edges11 ⟨0, by decide⟩).val (by decide) (d.uInit.isLt.trans (by decide))
    (d.edges11 ⟨0, by decide⟩).isLt (r0Digit d.rk0) dep

theorem bgsSignHi_at (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (base : Words E) (d : HMsgDecoded) :
    let h := seededReference E all sk seeds rows base
    let g := labels (lowHalf seeds) rows
    honestBgsHi h (skSeedOf sk) d = fun r dep => loNodeC (g (bgsEdgeSiteHi d r dep)) := by
  intro h g; funext r dep
  have h9 : 9 - r.val = 10 - (r.val + 1) := by omega
  simpa only [honestBgsHi, bgsEdgeSiteHi, h9] using
    bgsSignRoundGL4_at E all sk seeds rows base (bgsTree d) (r.val + 1)
      (bgsOwner d ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩).addr
      (d.edges11 ⟨r.val + 1, by omega⟩).val (by omega)
      (bgsOwner_addr_lt d ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩)
      (d.edges11 ⟨r.val + 1, by omega⟩).isLt (rglDigit (d.rkGL ⟨r.val, by omega⟩)) dep

private theorem bgsSignRoundG4_at (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (base : Words E)
    (tree : BitVec 64) (ow lf : Nat) (ho : ow < 256) (hlf : lf < 16) (digs : Fin 5 → Nat) :
    let h := seededReference E all sk seeds rows base
    let g := labels (lowHalf seeds) rows
    bgsSignRoundG4F h (skSeedOf sk) tree ow lf digs
      (fun x => bgsRoundRootC h (skSeedOf sk) tree 5 ((ow % 16) * 16 + x)) =
      ⟨loNodeC (g (guardAt 5 ow lf (capListG 4 - digs ⟨4, by decide⟩) tree)),
       fun dep => loNodeC (g (edgeAt 5 ow dep.val ((lf / 2 ^ (3 - dep.val)) ^^^ 1)
         (capListG dep.val - digs ⟨dep.val, by omega⟩) tree))⟩ := by
  intro h g
  unfold bgsSignRoundG4F
  congr 1
  · have hcap : capListG 4 ≤ 32 := by decide
    exact guard_planted E all sk seeds rows base 5 ow lf tree (by decide) ho hlf
      (capListG 4 - digs ⟨4, by decide⟩) (by omega)
  · funext dep
    have hrc : capListG dep.val = rowCap 5 dep.val := rfl
    change bgsEdgeChainF h 5 ow dep.val ((lf / 2 ^ (3 - dep.val)) ^^^ 1) tree 0
      (bgsSubtreeF h (skSeedOf sk) tree 5 ow
        (fun x => bgsRoundRootC h (skSeedOf sk) tree (10 - 5) ((ow % 16) * 16 + x))
        (3 - dep.val) ((lf / 2 ^ (3 - dep.val)) ^^^ 1))
      (capListG dep.val - digs ⟨dep.val, by omega⟩) =
      loNodeC (g (edgeAt 5 ow dep.val ((lf / 2 ^ (3 - dep.val)) ^^^ 1)
        (capListG dep.val - digs ⟨dep.val, by omega⟩) tree))
    rw [hrc]
    exact bgsSignRoundGL4_at E all sk seeds rows base tree 5 ow lf (by decide) ho hlf
      (fun j => digs ⟨j.val, by omega⟩) dep

theorem bgsSign5_at (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (base : Words E) (d : HMsgDecoded) :
    let h := seededReference E all sk seeds rows base
    let g := labels (lowHalf seeds) rows
    honestBgs5 h (skSeedOf sk) d =
      ⟨loNodeC (g (bgsGuardSite5 d)), fun dep => loNodeC (g (bgsEdgeSite5 d dep))⟩ :=
  bgsSignRoundG4_at E all sk seeds rows base (bgsTree d)
    (bgsOwner d ⟨5, by decide⟩).addr (d.edges11 ⟨5, by decide⟩).val
    (bgsOwner_addr_lt d ⟨5, by decide⟩) (d.edges11 ⟨5, by decide⟩).isLt (rgDigit d.rkG5)

theorem bgsSignLo_at (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (base : Words E) (d : HMsgDecoded) :
    let h := seededReference E all sk seeds rows base
    let g := labels (lowHalf seeds) rows
    honestBgsLo h (skSeedOf sk) d = fun r dep => loNodeC (g (bgsEdgeSiteLo d r dep)) := by
  intro h g; funext r dep
  have h4 : 4 - r.val = 10 - (r.val + 6) := by omega
  simpa only [honestBgsLo, bgsEdgeSiteLo, h4] using
    bgsSignRoundGL4_at E all sk seeds rows base (bgsTree d) (r.val + 6)
      (bgsOwner d ⟨r.val + 6, by unfold BGS_ROUNDS; omega⟩).addr
      (d.edges11 ⟨r.val + 6, by omega⟩).val (by omega)
      (bgsOwner_addr_lt d ⟨r.val + 6, by unfold BGS_ROUNDS; omega⟩)
      (d.edges11 ⟨r.val + 6, by omega⟩).isLt (rglDigit (d.rkGL ⟨4 + r.val, by omega⟩)) dep

private theorem bgsSignRoundG3_at (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (base : Words E)
    (tree : BitVec 64) (ow lf : Nat) (ho : ow < 256) (hlf : lf < 8) (digs : Fin 4 → Nat) :
    let h := seededReference E all sk seeds rows base
    let g := labels (lowHalf seeds) rows
    bgsSignRoundG3F h (skSeedOf sk) tree ow lf digs =
      ⟨loNodeC (g (guardAt 11 ow lf (capListL 3 - digs ⟨3, by decide⟩) tree)),
       fun dep => loNodeC (g (edgeAt 11 ow dep.val ((lf / 2 ^ (2 - dep.val)) ^^^ 1)
         (capListL dep.val - digs ⟨dep.val, by omega⟩) tree))⟩ := by
  intro h g
  unfold bgsSignRoundG3F
  congr 1
  · have hcap : capListL 3 ≤ 32 := by decide
    exact guard_planted E all sk seeds rows base 11 ow lf tree (by decide) ho (by omega)
      (capListL 3 - digs ⟨3, by decide⟩) (by omega)
  · funext dep
    let k := 2 - dep.val
    let sibIdx := (lf / 2 ^ k) ^^^ 1
    have hsub : 3 - k = dep.val + 1 := by dsimp [k]; omega
    have hsib : sibIdx < 2 ^ (3 - k) := sibling_lt_pow hlf (by dsimp [k]; omega)
    have hsib32 : sibIdx < 32 := hsib.trans_le
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 - k ≤ 3)).trans (by decide))
    have hd : dep.val < rowDepth 11 := by change dep.val < 3; exact dep.isLt
    have hcap : capListL dep.val ≤ 32 := by fin_cases dep <;> decide
    have hsrc : bgsSubtreeF h (skSeedOf sk) tree 11 ow (fun _ => zeroNodeC) k sibIdx =
        loNodeC (g (ownerAt 11 ow (dep.val + 1) sibIdx tree)) := by
      have hst := bgsSubtree_planted E all sk seeds rows base 11 ow tree (by decide) ho
        (fun _ => zeroNodeC) (fun _ _ h => (Nat.lt_irrefl 11 h).elim) (fun _ _ => rfl)
        k sibIdx (by change k ≤ 3; dsimp [k]; omega) (by change sibIdx < 2 ^ (3 - k); exact hsib)
      simpa only [rowDepth, ↓reduceIte, hsub] using hst
    exact edge_planted E all sk seeds rows base 11 ow dep.val sibIdx tree (by decide) ho hd
      hsib32 _ hsrc (capListL dep.val - digs ⟨dep.val, by omega⟩) (by omega)

theorem bgsSignL_at (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (base : Words E) (d : HMsgDecoded) :
    let h := seededReference E all sk seeds rows base
    let g := labels (lowHalf seeds) rows
    honestBgsL h (skSeedOf sk) d =
      ⟨loNodeC (g (bgsGuardSite11 d)), fun dep => loNodeC (g (bgsEdgeSiteL d dep))⟩ :=
  bgsSignRoundG3_at E all sk seeds rows base (bgsTree d)
    (bgsOwner d ⟨11, by decide⟩).addr d.edge11.val
    (bgsOwner_addr_lt d ⟨11, by decide⟩) d.edge11.isLt (rlDigit d.rkL)

theorem wotsSign_at (E : Finset Query) (all : structuredQueries ⊆ E) (sk : SecretKey)
    (seeds rows : Words Address) (base : Words E) (d : HMsgDecoded) (l : Fin 4)
    (ans : BitVec 256) (c : Fin (htL l)) :
    let h := seededReference E all sk seeds rows base
    let lf := htLeafIdx d.pos.val l
    let ta := htTreeAddr d.pos.val l
    let digit := receiptDigit l ans c
    chainNode h (skSeedOf sk) l lf ta c digit =
      loNodeC (labels (lowHalf seeds) rows (wotsSignSite d l ans c)) := by
  intro h lf ta digit
  have hl : lf < 4096 := (htLeafIdx_lt_pow d.pos.val l).trans_le (by fin_cases l <;> decide)
  have hc : c.val < 256 := c.isLt.trans_le ((htL_le_23 l).trans (by decide))
  have bound : htW l ≤ 256 := by fin_cases l <;> decide
  have step : digit ≤ 256 := (receiptDigit_le l ans c).trans bound
  have enc := wots_planted E all sk seeds rows base l lf c.val ta hl hc digit step
  simpa only [chainNode, wotsSignSite] using enc

theorem xmssAuth_at (E : Finset Query) (all : structuredQueries ⊆ E) (sk : SecretKey)
    (seeds rows : Words Address) (base : Words E) (d : HMsgDecoded) (l : Fin 4) :
    xmssAuthF (seededReference E all sk seeds rows base) (skSeedOf sk)
      l (htTreeAddr d.pos.val l) (htLeafIdx d.pos.val l) =
      tableAuth (labels (lowHalf seeds) rows) d l := by
  funext k
  have htree := htTreeAddr_toNat_lt d.pos.val l d.pos.isLt
  have hsib : (htLeafIdx d.pos.val l / 2 ^ k.val) ^^^ 1 < 2 ^ (htH l - k.val) :=
    sibling_lt_pow (htLeafIdx_lt_pow d.pos.val l) k.isLt
  exact xmss_planted E all sk seeds rows base l (htTreeAddr d.pos.val l) htree k.val _ k.isLt.le hsib

theorem xmssRoot_at (E : Finset Query) (all : structuredQueries ⊆ E) (sk : SecretKey)
    (seeds rows : Words Address) (base : Words E) (d : HMsgDecoded) (l : Fin 4) :
    xmssRoot256F (seededReference E all sk seeds rows base) (skSeedOf sk)
      l (htTreeAddr d.pos.val l) = labels (lowHalf seeds) rows (xmssRootSite d l) :=
  xmss_root_planted E all sk seeds rows base l (htTreeAddr d.pos.val l)
    (htTreeAddr_toNat_lt d.pos.val l d.pos.isLt)

open private publicLayout layoutAt from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem decode_kind_nine {q : Query} (tag : tagOf q = 0) (kind : kindOf q = 9) :
    decode q = none := by
  have e : publicLayout q = none := by
    unfold publicLayout
    rw [tag, kind]
    rfl
  simp only [decode, SecBlindGame.decodeFrame, e, Option.filter_none]

theorem kindNine_residual (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (base : Words E) (q : Query)
    (tag : tagOf q = 0) (kind : kindOf q = 9) :
    seededReference E all sk seeds rows base q = SecTransfer.extend E ∅ base q := by
  have safe : ¬ Security.SeedRequest sk q := by
    intro hs
    exact ((by decide : (0 : Nat) ≠ 1) (tag.symm.trans hs.1)).elim
  have value := seededReference_outside_seed sk E all seeds rows base q safe
  have unframed : decode q = none := decode_kind_nine tag kind
  simpa only [SecBlindGame.reference, unframed] using value

theorem signLayer_at (E : Finset Query) (all : structuredQueries ⊆ E) (sk : SecretKey)
    (seeds rows : Words Address) (base : Words E) (d : HMsgDecoded) (l : Fin 4) (child : BitVec 256) :
    let h := seededReference E all sk seeds rows base
    let g := labels (lowHalf seeds) rows
    let r := SecTransfer.extend E ∅ base
    let lf := htLeafIdx d.pos.val l
    let ta := htTreeAddr d.pos.val l
    signHtLayerF h (skSeedOf sk) d.pos.val l child = (do
      let ctr ← findWotsCtrF r l lf ta child (tableCarryTarget g d l)
      let ans := r (reqWotsDigest l.val lf ctr ta child)
      pure (layerReceipt g d l ctr ans, g (xmssRootSite d l))) := by
  intro h g r lf ta
  let target := tableCarryTarget g d l
  have oracleView (c : Nat) : h (reqWotsDigest l.val lf c ta child) = r (reqWotsDigest l.val lf c ta child) :=
    kindNine_residual E all sk seeds rows base _ (tagOf_reqWotsDigest ..) (kindOf_reqWotsDigest ..)
  have auth : xmssAuthF h (skSeedOf sk) l ta lf = tableAuth g d l :=
    xmssAuth_at E all sk seeds rows base d l
  have target_eq : htTargetF h (skSeedOf sk) d.pos.val l = target :=
    congrArg (fun f : Fin (htH l) → NodeM => carryTarget l (f (authZero l))) auth
  have ctr : findWotsCtrF h l lf ta child target = findWotsCtrF r l lf ta child target := by
    unfold findWotsCtrF
    simp only [oracleView]
  unfold signHtLayerF
  change (findWotsCtrF h l lf ta child (htTargetF h (skSeedOf sk) d.pos.val l) >>= _) = _
  rw [target_eq, ctr]
  cases found : findWotsCtrF r l lf ta child target with
  | none => exact (rfl : (none : Option (HtLayerSig l × BitVec 256)) = none)
  | some c =>
    let ans := r (reqWotsDigest l.val lf c ta child)
    have good : receiptValid l ans = true :=
      (Bool.and_eq_true_iff.mp (findCtrAux_some _ _ _ _ found).2.2.1).1
    have wots : (fun i : Fin (htL l) => wotsChainF h l lf i.val ta 0
          (loNodeC (h (reqPrfWots l.val lf i.val ta (skSeedOf sk))))
          (extractDigitC l (merkleWords ans).1 (merkleWords ans).2 i)) =
        fun i => loNodeC (g (wotsSignSite d l ans i)) := by
      funext i
      rw [← receiptDigit_eq good i]
      exact wotsSign_at E all sk seeds rows base d l ans i
    have root : xmssRoot256F h (skSeedOf sk) l ta = g (xmssRootSite d l) :=
      xmssRoot_at E all sk seeds rows base d l
    change some ((⟨fun i => wotsChainF h l lf i.val ta 0
      (loNodeC (h (reqPrfWots l.val lf i.val ta (skSeedOf sk))))
      (extractDigitC l (merkleWords (h (reqWotsDigest l.val lf c ta child))).1
        (merkleWords (h (reqWotsDigest l.val lf c ta child))).2 i),
      fun k => if k.val = 0 then carryClear l (xmssAuthF h (skSeedOf sk) l ta lf k)
        else xmssAuthF h (skSeedOf sk) l ta lf k,
      BitVec.ofNat (htCtrBits l) c⟩ : HtLayerSig l), xmssRoot256F h (skSeedOf sk) l ta) =
      some (layerReceipt g d l c ans, g (xmssRootSite d l))
    rw [oracleView, auth, root, wots]
    rfl

theorem htInput_zero (h : Hash) (sk : Node) (d : HMsgDecoded) :
    htInput h sk d 0 = bgsRoot256F h sk (bgsTree d) := rfl
theorem htInput_one (h : Hash) (sk : Node) (d : HMsgDecoded) :
    htInput h sk d 1 = htRoot h sk d 0 := rfl
theorem htInput_two (h : Hash) (sk : Node) (d : HMsgDecoded) :
    htInput h sk d 2 = htRoot h sk d 1 := rfl
theorem htInput_three (h : Hash) (sk : Node) (d : HMsgDecoded) :
    htInput h sk d 3 = htRoot h sk d 2 := rfl

theorem htInput_at (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (base : Words E) (d : HMsgDecoded) (l : Fin 4) :
    htInput (seededReference E all sk seeds rows base) (skSeedOf sk) d l =
      labels (lowHalf seeds) rows (htInputSite d l) := by
  fin_cases l
  · refine (htInput_zero _ _ _).trans ?_
    exact bgsRoot256_planted E all sk seeds rows base (bgsTree d)
  · refine (htInput_one _ _ _).trans ?_
    exact xmssRoot_at E all sk seeds rows base d 0
  · refine (htInput_two _ _ _).trans ?_
    exact xmssRoot_at E all sk seeds rows base d 1
  · refine (htInput_three _ _ _).trans ?_
    exact xmssRoot_at E all sk seeds rows base d 2

def makeReceipt (g : BlindCore.Table Address) (d : HMsgDecoded) (salt : Salt)
    (s0 : HtLayerSig 0) (s1 : HtLayerSig 1) (s2 : HtLayerSig 2) (s3 : HtLayerSig 3) : Sig :=
  { salt := salt
    uPath0 := loNodeC (g (bgsTopSite0 d))
    uPath := fun k => nodeAtM g (bgsTopSite d k)
    bgs0 := fun dep => loNodeC (g (bgsEdgeSite0 d dep))
    bgsHi := fun r dep => loNodeC (g (bgsEdgeSiteHi d r dep))
    bgs5 := ⟨loNodeC (g (bgsGuardSite5 d)), fun dep => loNodeC (g (bgsEdgeSite5 d dep))⟩
    bgsLo := fun r dep => loNodeC (g (bgsEdgeSiteLo d r dep))
    bgsL := ⟨loNodeC (g (bgsGuardSite11 d)), fun dep => loNodeC (g (bgsEdgeSiteL d dep))⟩
    ht := fun l => match l with
      | ⟨0, _⟩ => s0
      | ⟨1, _⟩ => s1
      | ⟨2, _⟩ => s2
      | ⟨3, _⟩ => gcClearTop s3
    validTail := true }

def signatureReceipt (g : BlindCore.Table Address) (residual : Hash)
    (d : HMsgDecoded) (salt : Salt) : Option Sig :=
  (signLayerReceipt g residual d 0).bind fun s0 =>
    (signLayerReceipt g residual d 1).bind fun s1 =>
      (signLayerReceipt g residual d 2).bind fun s2 =>
        (signLayerReceipt g residual d 3).bind fun s3 =>
          some (makeReceipt g d salt s0 s1 s2 s3)

theorem compareLayers {α : Type}
    (f : (l : Fin 4) → BitVec 256 → Option (HtLayerSig l × BitVec 256))
    (start r0 r1 r2 r3 : BitVec 256)
    (s0 : Option (HtLayerSig 0)) (s1 : Option (HtLayerSig 1))
    (s2 : Option (HtLayerSig 2)) (s3 : Option (HtLayerSig 3))
    (a0 : f 0 start = s0.map (fun x => (x, r0)))
    (a1 : f 1 r0 = s1.map (fun x => (x, r1)))
    (a2 : f 2 r1 = s2.map (fun x => (x, r2)))
    (a3 : f 3 r2 = s3.map (fun x => (x, r3)))
    (make : HtLayerSig 0 → HtLayerSig 1 → HtLayerSig 2 → HtLayerSig 3 → α) :
    (f 0 start).bind (fun x0 => (f 1 x0.2).bind (fun x1 => (f 2 x1.2).bind
      (fun x2 => (f 3 x2.2).bind (fun x3 => some (make x0.1 x1.1 x2.1 x3.1))))) =
      s0.bind (fun x0 => s1.bind (fun x1 => s2.bind (fun x2 => s3.bind
        (fun x3 => some (make x0 x1 x2 x3))))) := by
  rw [a0]
  cases s0 with
  | none => rfl
  | some x0 =>
    simp only [Option.map_some, Option.bind]
    rw [a1]
    cases s1 with
    | none => rfl
    | some x1 =>
      simp only [Option.map_some]
      rw [a2]
      cases s2 with
      | none => rfl
      | some x2 =>
        simp only [Option.map_some]
        rw [a3]
        cases s3 <;> rfl

theorem signature_at (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (base : Words E) (m : Message) :
    let h := seededReference E all sk seeds rows base
    let g := labels (lowHalf seeds) rows
    let residual := SecTransfer.extend E ∅ base
    let start := saltOf (h (reqPrfMsg (skPrfOf sk) m))
    signStructF h sk m = (do
      let pos ← findFtsCtrF h (gcTgtF h (skSeedOf sk)) start m
      let d := decodeHMsg (h (reqHMsgFolded (foldSalt start pos) m))
      signatureReceipt g residual d (foldSalt start pos)) := by
  intro h g residual start
  unfold signStructF
  change (findFtsCtrF h (gcTgtF h (skSeedOf sk)) start m).bind _ =
    (findFtsCtrF h (gcTgtF h (skSeedOf sk)) start m).bind _
  refine congrArg ((findFtsCtrF h (gcTgtF h (skSeedOf sk)) start m).bind) (funext fun pos => ?_)
  let salt := foldSalt start pos
  let d := decodeHMsg (h (reqHMsgFolded salt m))
  let f := fun l => signHtLayerF h (skSeedOf sk) d.pos.val l
  let c := fun l => g (htInputSite d l)
  let r := fun l => g (xmssRootSite d l)
  let o := fun l => signLayerReceipt g residual d l
  have step (l : Fin 4) : f l (c l) = (o l).map (fun s => (s, r l)) := by
    change signHtLayerF h (skSeedOf sk) d.pos.val l (c l) = _
    rw [signLayer_at E all sk seeds rows base d l (c l)]
    unfold o signLayerReceipt Option.map
    cases findWotsCtrF residual l (htLeafIdx d.pos.val l) (htTreeAddr d.pos.val l)
      (c l) (tableCarryTarget g d l) <;> rfl
  have init : bgsRoot256F h (skSeedOf sk) (bgsTree d) = c 0 :=
    (htInput_zero _ _ _).symm.trans (htInput_at E all sk seeds rows base d 0)
  let build (x0 : HtLayerSig 0) (x1 : HtLayerSig 1) (x2 : HtLayerSig 2) (x3 : HtLayerSig 3) : Sig :=
    { salt := salt
      uPath0 := bgsSignUPath0F h (skSeedOf sk) (bgsTree d) d.uInit.val
      uPath := bgsSignUPathF h (skSeedOf sk) (bgsTree d) d.uInit.val
      bgs0 := honestBgs0 h (skSeedOf sk) d
      bgsHi := honestBgsHi h (skSeedOf sk) d
      bgs5 := honestBgs5 h (skSeedOf sk) d
      bgsLo := honestBgsLo h (skSeedOf sk) d
      bgsL := honestBgsL h (skSeedOf sk) d
      ht := fun l => match l with
        | ⟨0, _⟩ => x0
        | ⟨1, _⟩ => x1
        | ⟨2, _⟩ => x2
        | ⟨3, _⟩ => gcClearTop x3
      validTail := true }
  have fields : build = makeReceipt g d salt := by
    funext x0 x1 x2 x3
    unfold build makeReceipt
    rw [bgsSignTop0_at E all sk seeds rows base d,
      bgsSignTop_at E all sk seeds rows base d,
      bgsSign0_at E all sk seeds rows base d,
      bgsSignHi_at E all sk seeds rows base d,
      bgsSign5_at E all sk seeds rows base d,
      bgsSignLo_at E all sk seeds rows base d,
      bgsSignL_at E all sk seeds rows base d]
  change (f 0 (bgsRoot256F h (skSeedOf sk) (bgsTree d))).bind
    (fun x0 => (f 1 x0.2).bind (fun x1 => (f 2 x1.2).bind
      (fun x2 => (f 3 x2.2).bind (fun x3 => some (build x0.1 x1.1 x2.1 x3.1))))) =
      signatureReceipt g residual d salt
  unfold signatureReceipt
  rw [init, ← fields]
  exact compareLayers f (c 0) (r 0) (r 1) (r 2) (r 3) (o 0) (o 1) (o 2) (o 3)
    (step 0) (step 1) (step 2) (step 3) build

/-! ### Signing Call Accounting, `bgsOpens`, and `openSign` -/

theorem findCtrSteps_eq (test : Nat → Bool) (fuel start : Nat) :
    findCtrSteps test fuel start =
      ((findCtrAux test fuel start).map (fun c => c + 1 - start)).getD fuel := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    by_cases accept : test start = true
    · simp [findCtrSteps, findCtrAux, accept]
    · simp only [findCtrSteps, findCtrAux, accept, Bool.false_eq_true, if_false, ih]
      cases found : findCtrAux test fuel (start + 1) with
      | none => simp [Nat.add_comm]
      | some c =>
        have startAt := (findCtrAux_some _ _ _ _ found).1
        simp only [Option.map_some, Option.getD_some]
        omega

theorem findCtrSteps_zero (test : Nat → Bool) (fuel : Nat) :
    findCtrSteps test fuel 0 = grindCalls fuel (findCtrAux test fuel 0) := by
  simpa only [grindCalls, Nat.sub_zero, Nat.succ_eq_add_one] using findCtrSteps_eq test fuel 0

def wotsFees (fts : Nat) (stop : Fin 4 → Option Nat) (cost : Fin 4 → Nat) : Nat :=
  fts + cost 0 +
  match stop 0 with
  | none => 0
  | some _ =>
    cost 1 +
    match stop 1 with
    | none => 0
    | some _ =>
      cost 2 +
      match stop 2 with
      | none => 0
      | some _ => cost 3

def receiptCost (stop : Option Nat) (g : BlindCore.Table Address)
    (r : Hash) (field : Nat → HMsgDecoded) : Nat :=
  let fts := grindCalls (FTS_MAX_CTR + 1) stop
  1 + match stop with
  | none => fts
  | some c =>
    let d := field c
    wotsFees fts (wotsStop g r d) (fun l => grindCalls (htGm l + 1) (wotsStop g r d l))

def bgsRoundLeaf (d : HMsgDecoded) (ri : Fin 12) : Nat :=
  if h : ri.val = 11 then d.edge11.val else (d.edges11 ⟨ri.val, by omega⟩).val

def bgsRoundDigits (d : HMsgDecoded) (ri : Fin 12) (j : Nat) : Nat :=
  if ri.val = 0 then if hj : j < 4 then r0Digit d.rk0 ⟨j, hj⟩ else 0
  else if h1 : ri.val < 5 then if hj : j < 4 then rglDigit (d.rkGL ⟨ri.val - 1, by omega⟩) ⟨j, hj⟩ else 0
  else if ri.val = 5 then if hj : j < 5 then rgDigit d.rkG5 ⟨j, hj⟩ else 0
  else if h2 : ri.val < 11 then if hj : j < 4 then rglDigit (d.rkGL ⟨ri.val - 2, by omega⟩) ⟨j, hj⟩ else 0
  else if hj : j < 4 then rlDigit d.rkL ⟨j, hj⟩ else 0

theorem bgsRoundDigits_le (d : HMsgDecoded) (ri : Fin 12) (j : Nat) :
    bgsRoundDigits d ri j ≤ rowCap ri.val j := by
  have hgl (k : Fin 9) : (if hj : j < 4 then rglDigit (d.rkGL k) ⟨j, hj⟩ else 0) ≤ capListGL j := by
    split
    · next hj =>
      have := rglDigit_le (d.rkGL k) ⟨j, hj⟩
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj' with rfl | rfl | rfl | rfl <;> simpa [capListGL, rglCaps] using this
    · exact Nat.zero_le _
  fin_cases ri
  · simp only [bgsRoundDigits, rowCap, ↓reduceIte]
    split
    · next hj =>
      have := r0Digit_le d.rk0 ⟨j, hj⟩
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj' with rfl | rfl | rfl | rfl <;> simpa [capList0, r0Caps] using this
    · exact Nat.zero_le _
  · exact hgl ⟨0, by decide⟩
  · exact hgl ⟨1, by decide⟩
  · exact hgl ⟨2, by decide⟩
  · exact hgl ⟨3, by decide⟩
  · simp only [bgsRoundDigits, rowCap, show (5 : Nat) ≠ 0 by decide, show ¬ (5 : Nat) < 5 by decide,
      ↓reduceIte, ↓reduceDIte]
    split
    · next hj =>
      have := rgDigit_le d.rkG5 ⟨j, hj⟩
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases hj' with rfl | rfl | rfl | rfl | rfl <;> simpa [capListG, rgCaps] using this
    · exact Nat.zero_le _
  · exact hgl ⟨4, by decide⟩
  · exact hgl ⟨5, by decide⟩
  · exact hgl ⟨6, by decide⟩
  · exact hgl ⟨7, by decide⟩
  · exact hgl ⟨8, by decide⟩
  · simp only [bgsRoundDigits, rowCap, show (11 : Nat) ≠ 0 by decide, show ¬ (11 : Nat) < 5 by decide,
      show (11 : Nat) ≠ 5 by decide, show ¬ (11 : Nat) < 11 by decide, ↓reduceIte, ↓reduceDIte]
    split
    · next hj =>
      have := rlDigit_le d.rkL ⟨j, hj⟩
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj' with rfl | rfl | rfl | rfl <;> simpa [capListL, rlCaps] using this
    · exact Nat.zero_le _

/-- Sites opened inside a single BGS round owner subtree (path owners, guarded chains if `ri ∈ {5, 11}`,
    active path edges `0..cap`, and sibling edges `(cap - dig)..cap`). -/
def bgsOwnerOpens (tree : BitVec 64) (ri ow lf depth : Nat) (steps : Nat → Nat) : List Address :=
  let owners := (List.range (depth + 1)).map fun k => ownerAt ri ow (depth - k) (lf / 2 ^ k) tree
  let guard := if rowHasGuard ri then
    let guardCap := rowCap ri depth
    ((List.range (guardCap + 1)).drop (guardCap - steps depth)).map (fun st => guardAt ri ow lf st tree)
  else []
  let edge := (List.range depth).flatMap fun k =>
    let dep := depth - k - 1
    let idx := lf / 2 ^ k
    let cap := rowCap ri dep
    let active := (List.range (cap + 1)).map (fun st => edgeAt ri ow dep idx st tree)
    let sibling := ((List.range (cap + 1)).drop (cap - steps dep)).map
      (fun st => edgeAt ri ow dep (idx ^^^ 1) st tree)
    active ++ sibling
  owners ++ guard ++ edge

/-- All `2^6 - 1 = 63` sites of the 5-level BGS top binary tree (`lvl = 0..5, p < 2^lvl`). -/
def bgsTopAll (tree : BitVec 64) : List Address :=
  (List.range 6).flatMap fun lvl => (List.range (2 ^ lvl)).map fun p => topAt lvl p tree

/-- Full BGS disclosure list for an honest signature with H_MSG fields `d`.
    Includes the entire 5-level top tree (`bgsTopAll`) plus the 12 honest round paths. -/
def bgsOpens (d : HMsgDecoded) : List Address :=
  let tree := bgsTree d
  let rounds := (List.finRange 12).flatMap fun ri =>
    bgsOwnerOpens tree ri.val (bgsOwner d ri).addr (bgsRoundLeaf d ri) (rowDepth ri.val)
      (bgsRoundDigits d ri)
  bgsTopAll tree ++ rounds

theorem mem_drop_range {n m x : Nat} (hm : m ≤ x) (hx : x < n) :
    x ∈ (List.range n).drop m := by
  have hlen : m ≤ (List.range n).length := by rw [List.length_range]; omega
  rw [List.mem_iff_getElem]
  refine ⟨x - m, ?_, ?_⟩
  · rw [List.length_drop, List.length_range]; omega
  · rw [List.getElem_drop, List.getElem_range]; omega

theorem mem_bgsTopAll {tree : BitVec 64} {lvl p : Nat} (hl : lvl ≤ 5) (hp : p < 2 ^ lvl) :
    topAt lvl p tree ∈ bgsTopAll tree :=
  List.mem_flatMap.mpr ⟨lvl, List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩⟩

theorem mem_bgsOpens_top {d : HMsgDecoded} {lvl p : Nat} (hl : lvl ≤ 5) (hp : p < 2 ^ lvl) :
    topAt lvl p (bgsTree d) ∈ bgsOpens d :=
  List.mem_append_left _ (mem_bgsTopAll hl hp)

theorem mem_bgsOwnerOpens_owner {tree : BitVec 64} {ri ow lf depth k : Nat} {steps : Nat → Nat}
    (hk : k ≤ depth) :
    ownerAt ri ow (depth - k) (lf / 2 ^ k) tree ∈ bgsOwnerOpens tree ri ow lf depth steps :=
  List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩))

theorem mem_bgsOwnerOpens_guard {tree : BitVec 64} {ri ow lf depth st : Nat} {steps : Nat → Nat}
    (hg : rowHasGuard ri = true)
    (hlo : rowCap ri depth - steps depth ≤ st) (hhi : st ≤ rowCap ri depth) :
    guardAt ri ow lf st tree ∈ bgsOwnerOpens tree ri ow lf depth steps := by
  apply List.mem_append_left; apply List.mem_append_right
  simp only [hg, ↓reduceIte]
  exact List.mem_map.mpr ⟨st, mem_drop_range hlo (by omega), rfl⟩

theorem mem_bgsOwnerOpens_sib {tree : BitVec 64} {ri ow lf depth dep st : Nat} {steps : Nat → Nat}
    (hd : dep < depth) (hlo : rowCap ri dep - steps dep ≤ st) (hhi : st ≤ rowCap ri dep) :
    edgeAt ri ow dep ((lf / 2 ^ (depth - 1 - dep)) ^^^ 1) st tree ∈
      bgsOwnerOpens tree ri ow lf depth steps := by
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨depth - 1 - dep, List.mem_range.mpr (by omega), ?_⟩
  have hdep : depth - (depth - 1 - dep) - 1 = dep := by omega
  rw [hdep]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨st, mem_drop_range hlo (by omega), rfl⟩)

theorem mem_bgsOwnerOpens_act {tree : BitVec 64} {ri ow lf depth dep st : Nat} {steps : Nat → Nat}
    (hd : dep < depth) (hhi : st ≤ rowCap ri dep) :
    edgeAt ri ow dep (lf / 2 ^ (depth - 1 - dep)) st tree ∈
      bgsOwnerOpens tree ri ow lf depth steps := by
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨depth - 1 - dep, List.mem_range.mpr (by omega), ?_⟩
  have hdep : depth - (depth - 1 - dep) - 1 = dep := by omega
  rw [hdep]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨st, List.mem_range.mpr (by omega), rfl⟩)

theorem mem_bgsOpens_round {d : HMsgDecoded} (ri : Fin 12) {a : Address}
    (h : a ∈ bgsOwnerOpens (bgsTree d) ri.val (bgsOwner d ri).addr (bgsRoundLeaf d ri)
      (rowDepth ri.val) (bgsRoundDigits d ri)) :
    a ∈ bgsOpens d :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨ri, List.mem_finRange ri, h⟩)

theorem installLabels_paired (g : BlindCore.Table Address) (sites : List Address)
    (seen : BlindCore.Record Address) (paired : PairedExposed seen)
    (together : ∀ q f, decode q = some f → wideOutput q = false →
      ∀ a ∈ f.inputs, ∀ b ∈ f.inputs, a.1 ∈ sites ↔ b.1 ∈ sites) :
    PairedExposed (installLabels g sites seen) := by
  intro q f decoded narrow a ha b hb
  by_cases opened : a.1 ∈ sites
  · simp only [installLabels, if_pos opened, if_pos ((together q f decoded narrow a ha b hb).mp opened),
      reduceCtorEq]
  · have other := fun hm => opened ((together q f decoded narrow a ha b hb).mpr hm)
    simpa only [installLabels, if_neg opened, if_neg other] using paired q f decoded narrow a ha b hb

private theorem bgsTopSite0_mem (d : HMsgDecoded) : bgsTopSite0 d ∈ bgsOpens d :=
  mem_bgsOpens_top le_rfl (Nat.xor_lt_two_pow d.uInit.isLt (by decide : 1 < 2 ^ 5))

private theorem bgsTopSite_mem (d : HMsgDecoded) (k : Fin 4) : bgsTopSite d k ∈ bgsOpens d := by
  apply mem_bgsOpens_top (by omega)
  have h5 : 5 - (k.val + 1) = 4 - k.val := by omega
  rw [← h5]
  exact sibling_lt_pow d.uInit.isLt (by omega)

private theorem bgsEdgeSite0_mem (d : HMsgDecoded) (dep : Fin 4) : bgsEdgeSite0 d dep ∈ bgsOpens d := by
  have hmem := mem_bgsOpens_round (d := d) ⟨0, by decide⟩
    (mem_bgsOwnerOpens_sib (dep := dep.val) (st := rowCap 0 dep.val - bgsRoundDigits d ⟨0, by decide⟩ dep.val)
      (by change dep.val < 4; exact dep.isLt) le_rfl (Nat.sub_le ..))
  have how : (bgsOwner d ⟨0, by decide⟩).addr = d.uInit.val := by
    rw [bgsOwner_zero, initOwner_addr]
  have hdig : bgsRoundDigits d ⟨0, by decide⟩ dep.val = r0Digit d.rk0 dep := by
    simp [bgsRoundDigits, dep.isLt]
  have hlf : bgsRoundLeaf d ⟨0, by decide⟩ = (d.edges11 ⟨0, by decide⟩).val := rfl
  have hD : rowDepth 0 = 4 := rfl
  simpa only [bgsEdgeSite0, how, hlf, hD, hdig] using hmem

private theorem bgsEdgeSiteHi_mem (d : HMsgDecoded) (r : Fin 4) (dep : Fin 4) :
    bgsEdgeSiteHi d r dep ∈ bgsOpens d := by
  let ri : Fin 12 := ⟨r.val + 1, by omega⟩
  have hmem := mem_bgsOpens_round (d := d) ri
    (mem_bgsOwnerOpens_sib (dep := dep.val) (st := rowCap ri.val dep.val - bgsRoundDigits d ri dep.val)
      (by simp only [rowDepth, show ri.val ≠ 11 by dsimp [ri]; omega, ↓reduceIte]; exact dep.isLt)
      le_rfl (Nat.sub_le ..))
  have hdig : bgsRoundDigits d ri dep.val = rglDigit (d.rkGL ⟨r.val, by omega⟩) dep := by
    unfold bgsRoundDigits
    simp only [ri, show r.val + 1 ≠ 0 by omega, show r.val + 1 < 5 by omega, dep.isLt,
      ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel]
  have hlf : bgsRoundLeaf d ri = (d.edges11 ⟨r.val + 1, by omega⟩).val := by
    simp only [bgsRoundLeaf, ri, show r.val + 1 ≠ 11 by omega, ↓reduceDIte]
  have hD : rowDepth ri.val = 4 := if_neg (by dsimp [ri]; omega)
  simpa only [bgsEdgeSiteHi, hlf, hD, hdig, ri] using hmem

private theorem bgsGuardSite5_mem (d : HMsgDecoded) : bgsGuardSite5 d ∈ bgsOpens d := by
  let ri : Fin 12 := ⟨5, by decide⟩
  have hmem := mem_bgsOpens_round (d := d) ri
    (mem_bgsOwnerOpens_guard (st := rowCap 5 4 - bgsRoundDigits d ri 4)
      (by decide) le_rfl (Nat.sub_le ..))
  have hdig : bgsRoundDigits d ri 4 = rgDigit d.rkG5 ⟨4, by decide⟩ := by
    simp [bgsRoundDigits, ri]
  have hlf : bgsRoundLeaf d ri = (d.edges11 ⟨5, by decide⟩).val := rfl
  have hD : rowDepth 5 = 4 := rfl
  have hrc : rowCap 5 4 = capListG 4 := rfl
  simpa only [bgsGuardSite5, hlf, hD, hrc, hdig, ri] using hmem

private theorem bgsEdgeSite5_mem (d : HMsgDecoded) (dep : Fin 4) : bgsEdgeSite5 d dep ∈ bgsOpens d := by
  let ri : Fin 12 := ⟨5, by decide⟩
  have hmem := mem_bgsOpens_round (d := d) ri
    (mem_bgsOwnerOpens_sib (dep := dep.val) (st := rowCap 5 dep.val - bgsRoundDigits d ri dep.val)
      (by change dep.val < 4; exact dep.isLt) le_rfl (Nat.sub_le ..))
  have hdig : bgsRoundDigits d ri dep.val = rgDigit d.rkG5 ⟨dep.val, by omega⟩ := by
    unfold bgsRoundDigits
    simp only [ri, show (5 : Nat) ≠ 0 by decide, show ¬ (5 : Nat) < 5 by decide,
      show dep.val < 5 by omega, ↓reduceDIte, ↓reduceIte]
  have hlf : bgsRoundLeaf d ri = (d.edges11 ⟨5, by decide⟩).val := rfl
  have hD : rowDepth 5 = 4 := rfl
  have hrc : rowCap 5 dep.val = capListG dep.val := rfl
  simpa only [bgsEdgeSite5, hlf, hD, hrc, hdig, ri] using hmem

private theorem bgsEdgeSiteLo_mem (d : HMsgDecoded) (r : Fin 5) (dep : Fin 4) :
    bgsEdgeSiteLo d r dep ∈ bgsOpens d := by
  let ri : Fin 12 := ⟨r.val + 6, by omega⟩
  have hmem := mem_bgsOpens_round (d := d) ri
    (mem_bgsOwnerOpens_sib (dep := dep.val) (st := rowCap ri.val dep.val - bgsRoundDigits d ri dep.val)
      (by simp only [rowDepth, show ri.val ≠ 11 by dsimp [ri]; omega, ↓reduceIte]; exact dep.isLt)
      le_rfl (Nat.sub_le ..))
  have hdig : bgsRoundDigits d ri dep.val = rglDigit (d.rkGL ⟨4 + r.val, by omega⟩) dep := by
    unfold bgsRoundDigits
    simp only [ri, show r.val + 6 ≠ 0 by omega, show ¬ r.val + 6 < 5 by omega,
      show r.val + 6 ≠ 5 by omega, show r.val + 6 < 11 by omega, dep.isLt, ↓reduceDIte, ↓reduceIte,
      show r.val + 6 - 2 = 4 + r.val by omega]
  have hlf : bgsRoundLeaf d ri = (d.edges11 ⟨r.val + 6, by omega⟩).val := by
    simp only [bgsRoundLeaf, ri, show r.val + 6 ≠ 11 by omega, ↓reduceDIte]
  have hD : rowDepth ri.val = 4 := if_neg (by dsimp [ri]; omega)
  simpa only [bgsEdgeSiteLo, hlf, hD, hdig, ri] using hmem

private theorem bgsGuardSite11_mem (d : HMsgDecoded) : bgsGuardSite11 d ∈ bgsOpens d := by
  let ri : Fin 12 := ⟨11, by decide⟩
  have hmem := mem_bgsOpens_round (d := d) ri
    (mem_bgsOwnerOpens_guard (st := rowCap 11 3 - bgsRoundDigits d ri 3)
      (by decide) le_rfl (Nat.sub_le ..))
  have hdig : bgsRoundDigits d ri 3 = rlDigit d.rkL ⟨3, by decide⟩ := by
    simp [bgsRoundDigits, ri]
  have hlf : bgsRoundLeaf d ri = d.edge11.val := rfl
  have hD : rowDepth 11 = 3 := rfl
  have hrc : rowCap 11 3 = capListL 3 := rfl
  simpa only [bgsGuardSite11, hlf, hD, hrc, hdig, ri] using hmem

private theorem bgsEdgeSiteL_mem (d : HMsgDecoded) (dep : Fin 3) : bgsEdgeSiteL d dep ∈ bgsOpens d := by
  let ri : Fin 12 := ⟨11, by decide⟩
  have hmem := mem_bgsOpens_round (d := d) ri
    (mem_bgsOwnerOpens_sib (dep := dep.val) (st := rowCap 11 dep.val - bgsRoundDigits d ri dep.val)
      (by change dep.val < 3; exact dep.isLt) le_rfl (Nat.sub_le ..))
  have hdig : bgsRoundDigits d ri dep.val = rlDigit d.rkL ⟨dep.val, by omega⟩ := by
    unfold bgsRoundDigits
    simp only [ri, show (11 : Nat) ≠ 0 by decide, show ¬ (11 : Nat) < 5 by decide,
      show (11 : Nat) ≠ 5 by decide, show ¬ (11 : Nat) < 11 by decide,
      show dep.val < 4 by omega, ↓reduceDIte, ↓reduceIte]
  have hlf : bgsRoundLeaf d ri = d.edge11.val := rfl
  have hD : rowDepth 11 = 3 := rfl
  have hrc : rowCap 11 dep.val = capListL dep.val := rfl
  simpa only [bgsEdgeSiteL, hlf, hD, hrc, hdig, ri] using hmem

theorem makeReceipt_installed (g : BlindCore.Table Address) (d : HMsgDecoded)
    (salt : Salt) (s0 : HtLayerSig 0) (s1 : HtLayerSig 1) (s2 : HtLayerSig 2) (s3 : HtLayerSig 3)
    (seen : BlindCore.Record Address) :
    makeReceipt (recordTable (installLabels g (bgsOpens d) seen)) d salt s0 s1 s2 s3 =
      makeReceipt g d salt s0 s1 s2 s3 := by
  have read {a : Address} (mem : a ∈ bgsOpens d) :
      recordTable (installLabels g (bgsOpens d) seen) a = g a :=
    recordTable_installed g _ seen mem
  simp only [makeReceipt, nodeAtM,
    read (bgsTopSite0_mem d), read (bgsTopSite_mem d _),
    read (bgsEdgeSite0_mem d _), read (bgsEdgeSiteHi_mem d _ _),
    read (bgsGuardSite5_mem d), read (bgsEdgeSite5_mem d _),
    read (bgsEdgeSiteLo_mem d _ _),
    read (bgsGuardSite11_mem d), read (bgsEdgeSiteL_mem d _)]

theorem openLayer_fixed (g : BlindCore.Table Address) (r : Hash)
    (d : HMsgDecoded) (l : Fin 4) (s : SecBlindGame.State Address) (bad : Bool)
    (valid : SecBlindGame.Coherent decode g r s) :
    ∃ next : SecBlindGame.State Address, SecBlindGame.Coherent decode g r next ∧
      ((simulateQ (BlindCore.fixedMonitor g r) (openLayer d l s)).run (s.seen, bad)) =
      pure ((signLayerReceipt g r d l, grindCalls (htGm l + 1) (wotsStop g r d l), next),
        next.seen, bad) :=
  openLayer_fixed_for g r d l s bad valid
    (fun _ => decode_kind_nine (tagOf_reqWotsDigest ..) (kindOf_reqWotsDigest ..))

variable (tgt) in
def openSign (r : Row) (s : SecBlindGame.State Address) :
    OracleComp (BlindCore.Blind Address) (Option (Bytes SIG_BYTES) × Nat × SecBlindGame.State Address) := do
  match (SecAdvance.stop tgt) r with
  | none => pure (none, 1 + (FTS_MAX_CTR + 1), s)
  | some ctr =>
    let d := decodeHMsg (r.2 (Fin.ofNat _ ctr))
    let charge := 1 + (ctr + 1)
    let (first, count, s') ← openLayer d 0 s
    let charge := charge + count
    let some l0 := first | pure (none, charge, s')
    let (second, count, s') ← openLayer d 1 s'
    let charge := charge + count
    let some l1 := second | pure (none, charge, s')
    let (third, count, s') ← openLayer d 2 s'
    let charge := charge + count
    let some l2 := third | pure (none, charge, s')
    let (fourth, count, s') ← openLayer d 3 s'
    let charge := charge + count
    let some l3 := fourth | pure (none, charge, s')
    let seen ← exposeSites (bgsOpens d) s'.seen
    let sig := makeReceipt (recordTable seen) d (foldSalt (saltOf r.1) ctr) l0 l1 l2 l3
    pure (some (WireCodec.encodeSig sig), charge, {s' with seen := seen})

/-! ### Blind Game State Machine & Tape Observation -/

abbrev BlindGameSpec := SecAdvance.TapeSpec + BlindCore.Blind Address

def liftBlind {α : Type} (p : OracleComp (BlindCore.Blind Address) α) :
    OracleComp BlindGameSpec α :=
  simulateQ (fun q => (liftM (BlindGameSpec.query (.inr q)) : OracleComp BlindGameSpec _)) p

structure BlindGameState where
  circuit : SecBlindGame.State Address
  remaining : Nat
  log : GameLog
  trace : List Query

variable (tgt) in
noncomputable def blindStep (hi : SecBlindGame.HighTable Address) :
    (q : GameSpec.Domain) → BlindGameState →
      OracleComp BlindGameSpec (Option (GameSpec.Range q) × BlindGameState)
  | .inl (.inl n), s => do
    let response ← BlindGameSpec.query (.inl (.inl (.inl n)))
    pure (some response, s)
  | .inl (.inr q), s => do
    if s.remaining = 0 then return (none, s)
    let next := {s with remaining := s.remaining - 1, trace := q :: s.trace}
    if tagOf q = 3 then
      let response ← BlindGameSpec.query (.inl (.inl (.inr q)))
      pure (some response, next)
    else
      let (response, circuit) ← liftBlind (SecBlindGame.request decode hi q s.circuit)
      pure (some response, {next with circuit := circuit})
  | .inr m, s => do
    if LIFETIME ≤ s.log.length then return (none, s)
    let row ← BlindGameSpec.query (.inl (.inr m))
    let (reply, cost, circuit) ← liftBlind ((openSign tgt) row s.circuit)
    if cost > s.remaining then return (none, {s with circuit := circuit})
    let next : BlindGameState := {s with
      circuit := circuit
      remaining := s.remaining - cost
      log := ⟨m, reply⟩ :: s.log }
    pure (some reply, next)

variable (tgt) in
noncomputable def blindRun {α : Type} (hi : SecBlindGame.HighTable Address)
    (p : OracleComp GameSpec α) :
    BlindGameState → OracleComp BlindGameSpec (Option α × BlindGameState) :=
  OracleComp.construct (fun x s => pure (some x, s)) (fun q _ tails s => do
    let (answer, next) ← (blindStep tgt) hi q s
    match answer with
    | none => pure (none, next)
    | some x => tails x next) p

/-- The two level-7 top-tree sites whose labels carry the gate target. -/
abbrev topSite7 (j : Nat) : Address := xmssAt 3 7 j 0#64

/-- Gate target from the two level-7 top-tree labels (`T7[bit36 ^^^ 1]`, low 16 bits). -/
def tgtOfNodes (n0 n1 : BitVec 256) : Nat → Nat :=
  fun pos => gcTarget (loNodeM (if ((pos / 2 ^ 36) % 2) ^^^ 1 = 0 then n0 else n1))

/-- Gate target read from a planted low table: the low 16 bits of the level-7 top-tree node on the
other side of the position's bit 36. -/
def tableTgt (g : BlindCore.Table Address) : Nat → Nat :=
  fun pos => gcTarget (loNodeM (g (xmssAt 3 7 (((pos / 2 ^ 36) % 2) ^^^ 1) 0#64)))

theorem top_bit_xor_lt (pos : Nat) : ((pos / 2 ^ 36) % 2) ^^^ 1 < 2 := by
  rcases Nat.mod_two_eq_zero_or_one (pos / 2 ^ 36) with h | h <;> rw [h] <;> decide

theorem tgtOfNodes_table (g : BlindCore.Table Address) :
    tgtOfNodes (g (topSite7 0)) (g (topSite7 1)) = tableTgt g := by
  funext pos
  unfold tgtOfNodes tableTgt topSite7
  rcases Nat.mod_two_eq_zero_or_one (pos / 2 ^ 36) with h | h <;> rw [h] <;> rfl

/-- The planted reference hash has the table's gate target. -/
theorem gcTgtF_seededReference (E : Finset Query) (all : structuredQueries ⊆ E) (sk : SecretKey)
    (seeds rows : Words Address) (base : Words E) :
    gcTgtF (seededReference E all sk seeds rows base) (skSeedOf sk) =
      tableTgt (labels (lowHalf seeds) rows) := by
  funext pos
  unfold gcTgtF tableTgt
  rw [xmss_planted E all sk seeds rows base ⟨3, by decide⟩ 0#64 (by decide) 7
    (((pos / 2 ^ 36) % 2) ^^^ 1) (by decide) (lt_of_lt_of_le (top_bit_xor_lt pos) (by decide))]

/-- Seen record after the three start reveals (keygen root and the two level-7 top-tree sites). -/
def startSeen (root n0 n1 : BitVec 256) : BlindCore.Record Address :=
  Function.update (Function.update (Function.update (fun _ => none) keygenRoot (some root))
    (topSite7 0) (some n0)) (topSite7 1) (some n1)

/-- The three start reveals: the keygen root and the two level-7 top-tree sites. -/
def startReveals : OracleComp (BlindCore.Blind Address) (BitVec 256 × BitVec 256 × BitVec 256) := do
  let g ← SecBlindGame.disclose keygenRoot
  let n0 ← SecBlindGame.disclose (topSite7 0)
  let n1 ← SecBlindGame.disclose (topSite7 1)
  pure (g, n0, n1)

/-- Record after the three start reveals answered from table `g`. -/
def revealedRecord (g : BlindCore.Table Address) (st : BlindCore.Record Address) : BlindCore.Record Address :=
  Function.update (Function.update (Function.update st keygenRoot (some (g keygenRoot)))
    (topSite7 0) (some (g (topSite7 0)))) (topSite7 1) (some (g (topSite7 1)))

theorem startReveals_monitor (g : BlindCore.Table Address) (st : BlindCore.Record Address) (bad : Bool) :
    (simulateQ (BlindCore.monitor g) startReveals).run (st, bad) =
      pure ((g keygenRoot, g (topSite7 0), g (topSite7 1)), revealedRecord g st, bad) := by
  simp only [startReveals, SecBlindGame.disclose, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, BlindCore.monitor, BlindCore.records, pure_bind]
  rfl

theorem startReveals_fixed (g : BlindCore.Table Address) (r : Hash) (st : BlindCore.Record Address)
    (bad : Bool) :
    (simulateQ (BlindCore.fixedMonitor g r) startReveals).run (st, bad) =
      pure ((g keygenRoot, g (topSite7 0), g (topSite7 1)), revealedRecord g st, bad) := by
  simp only [startReveals, SecBlindGame.disclose, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, BlindCore.fixedMonitor, BlindCore.records, pure_bind]
  rfl

/-- The blind game: reveal the keygen root and the two level-7 top-tree sites (the gate target), then
run the adversary with the target read from the revealed labels. -/
noncomputable def blindGame (hi : SecBlindGame.HighTable Address) (a : F5Adversary)
    (Q : Nat) : OracleComp BlindGameSpec (Option GameOutput × BlindGameState) := do
  let v ← liftBlind startReveals
  let circuit : SecBlindGame.State Address := ⟨startSeen v.1 v.2.1 v.2.2, ∅⟩
  (blindRun (tgtOfNodes v.2.1 v.2.2)) hi (queryGame a (packNode16 (merkleWords v.1)))
    ⟨circuit, Q - KEYGEN_CALLS, [], []⟩

theorem blindStep_budget (hi : SecBlindGame.HighTable Address) (q : GameSpec.Domain)
    (s : BlindGameState) (out : Option (GameSpec.Range q) × BlindGameState)
    (run : out ∈ support ((blindStep tgt) hi q s)) :
    out.2.trace.length + out.2.remaining ≤ s.trace.length + s.remaining := by
  rcases q with (⟨coin | hash⟩ | msg)
  · simp only [blindStep, mem_support_bind_iff, mem_support_pure_iff] at run
    obtain ⟨_, _, rfl⟩ := run
    exact le_rfl
  · by_cases room : s.remaining = 0
    · simp only [blindStep, room, if_true, mem_support_pure_iff] at run
      subst out
      exact le_rfl
    · by_cases tag : tagOf hash = 3
      · simp only [blindStep, room, if_false, tag, if_true,
          mem_support_bind_iff, mem_support_pure_iff] at run
        obtain ⟨_, _, rfl⟩ := run
        simp only [List.length_cons]
        omega
      · simp only [blindStep, room, tag, if_false, mem_support_bind_iff, mem_support_pure_iff] at run
        obtain ⟨⟨_, _⟩, _, rfl⟩ := run
        simp only [List.length_cons]
        omega
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [blindStep, cap, if_true, mem_support_pure_iff] at run
      subst out
      exact le_rfl
    · simp only [blindStep, cap, if_false, mem_support_bind_iff] at run
      obtain ⟨_, _, ⟨reply, cost, circuit⟩, _, tail⟩ := run
      by_cases expensive : cost > s.remaining
      · simp only [expensive, if_true, mem_support_pure_iff] at tail
        subst out
        exact le_rfl
      · simp only [expensive, if_false, mem_support_pure_iff] at tail
        subst out
        exact Nat.add_le_add_left (Nat.sub_le _ _) _

theorem blindRun_budget {α : Type} (hi : SecBlindGame.HighTable Address)
    (p : OracleComp GameSpec α) (s : BlindGameState)
    (out : Option α × BlindGameState) (run : out ∈ support ((blindRun tgt) hi p s)) :
    out.2.trace.length + out.2.remaining ≤ s.trace.length + s.remaining := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp only [blindRun, construct_pure, mem_support_pure_iff] at run
    subst out
    exact le_rfl
  | query_bind q k ih =>
    simp only [blindRun, construct_query_bind, mem_support_bind_iff] at run
    obtain ⟨⟨answer, next⟩, step, tail⟩ := run
    have budget := blindStep_budget hi q s (answer, next) step
    cases answer with
    | none =>
      simp only [mem_support_pure_iff] at tail
      subst out
      exact budget
    | some x => exact (ih x next tail).trans budget

theorem blindGame_budget (hi : SecBlindGame.HighTable Address) (a : F5Adversary) (Q : Nat)
    (out : Option GameOutput × BlindGameState) (run : out ∈ support (blindGame hi a Q)) :
    out.2.trace.length ≤ Q - KEYGEN_CALLS := by
  simp only [blindGame, mem_support_bind_iff] at run
  obtain ⟨v, _, rest⟩ := run
  let circuit : SecBlindGame.State Address := ⟨startSeen v.1 v.2.1 v.2.2, ∅⟩
  let start : BlindGameState := ⟨circuit, Q - KEYGEN_CALLS, [], []⟩
  have charged : out.2.trace.length + out.2.remaining ≤ 0 + (Q - KEYGEN_CALLS) :=
    blindRun_budget (tgt := tgtOfNodes v.2.1 v.2.2) hi (queryGame a (packNode16 (merkleWords v.1))) start out rest
  exact Nat.le_trans (Nat.le_add_right _ _) (by simpa only [Nat.zero_add] using charged)

abbrev BindingState := BlindCore.Record Address × Bool

noncomputable def tapeBlindHandler (g : BlindCore.Table Address) :
    QueryImpl BlindGameSpec (StateT BindingState (OracleComp SecAdvance.TapeSpec))
  | .inl q => fun state => do
    let response ← SecAdvance.TapeSpec.query q
    pure (response, state)
  | .inr q => fun state =>
    liftM ((BlindCore.monitor g q).run state)

noncomputable def tapeBlindRun {α : Type} (g : BlindCore.Table Address)
    (p : OracleComp BlindGameSpec α) (state : BindingState) :
    OracleComp SecAdvance.TapeSpec (α × BindingState) :=
  (simulateQ (tapeBlindHandler g) p).run state

theorem tapeBlindRun_support {α : Type} (g : BlindCore.Table Address)
    (p : OracleComp BlindGameSpec α) (state : BindingState) (out : α × BindingState)
    (run : out ∈ support (tapeBlindRun g p state)) : out.1 ∈ support p := by
  induction p using OracleComp.inductionOn generalizing state with
  | pure a =>
    simp only [tapeBlindRun, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at run ⊢
    exact congrArg Prod.fst run
  | query_bind q k ih =>
    rw [tapeBlindRun, run_simulateQ_query_bind, mem_support_bind_iff] at run
    obtain ⟨step, _, tail⟩ := run
    rw [mem_support_bind_iff]
    exact ⟨step.1, by simp, ih step.1 step.2 tail⟩

noncomputable def tapeBlindGame (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (a : F5Adversary) (Q : Nat) :
    OracleComp SecAdvance.TapeSpec ((Option GameOutput × BlindGameState) × BindingState) :=
  tapeBlindRun g (blindGame hi a Q) (fun _ => none, false)

theorem tapeBlindGame_budget (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (a : F5Adversary) (Q : Nat) (out : (Option GameOutput × BlindGameState) × BindingState)
    (run : out ∈ support (tapeBlindGame g hi a Q)) :
    out.1.2.trace.length ≤ Q - KEYGEN_CALLS :=
  blindGame_budget hi a Q out.1 (tapeBlindRun_support g _ _ out run)

structure TapeObservation (α : Type) where
  coverage : SecCoverage.Observed α
  advanced : Bool

open private AdvanceMark from ShrincsGolfCandidate.F5_2871.SecAdvance in
variable (tgt) in
noncomputable def tapeObserve {α : Type} (history : List HMsgDecoded)
    (p : OracleComp SecAdvance.TapeSpec α) :
    SecCoverage.TapeState → ProbComp (TapeObservation α) := by
  classical
  exact OracleComp.construct (fun x state => pure ⟨⟨x, state, [], false⟩, false⟩)
    (fun q _ tails state => do
      let (x, next) ← (SecCoverage.step tgt) q state
      (fun z => ⟨(SecCoverage.record tgt) history state q x z.coverage,
        decide ((AdvanceMark tgt) state.1 q x) || z.advanced⟩) <$> tails x next) p

theorem tapeObserve_coverage {α : Type} (history : List HMsgDecoded)
    (p : OracleComp SecAdvance.TapeSpec α) (s : SecCoverage.TapeState) :
    TapeObservation.coverage <$> (tapeObserve tgt) history p s = (SecCoverage.observe tgt) history p s := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x => simp only [tapeObserve, SecCoverage.observe, construct_pure, map_pure]
  | query_bind q k ih =>
    simp only [tapeObserve, SecCoverage.observe, construct_query_bind, map_bind, Functor.map_map]
    apply bind_congr
    intro x
    have same := congrArg (fun p => (SecCoverage.record tgt) history s q x.1 <$> p) (ih x.1 x.2)
    simpa only [Functor.map_map, Function.comp_def, tapeObserve, SecCoverage.observe] using same

theorem tapeObserve_budgeted_coverage (cov : (SecCoverage.CoverageBound tgt)) {α : Type} (n Q : Nat)
    (lifetime : n ≤ LIFETIME)
    (program : List Row → OracleComp SecAdvance.TapeSpec α)
    (bounded : ∀ t z, z ∈ support ((tapeObserve tgt) ((signingHistory tgt) t) (program t)
      (SecAdvance.initial, t)) → z.coverage.calls.length ≤ Q) :
    Pr[fun z => z.coverage.hit = true | SecAdvance.sample n >>= fun t =>
      (tapeObserve tgt) ((signingHistory tgt) t) (program t) (SecAdvance.initial, t)] ≤
      (Q : ENNReal) * Rates.rLo := by
  have law (t : List Row) :
      Pr[fun z => z.coverage.hit = true |
        (tapeObserve tgt) ((signingHistory tgt) t) (program t) (SecAdvance.initial, t)] =
      Pr[fun z => z.hit = true | (SecCoverage.observe tgt) ((signingHistory tgt) t) (program t)
        (SecAdvance.initial, t)] := by
    rw [← tapeObserve_coverage, probEvent_map]
    rfl
  simp only [probEvent_bind_eq_expectedValue, law]
  simpa only [probEvent_bind_eq_expectedValue] using adaptiveTapeCoverage cov n Q lifetime program
    (fun t z run => by
      rw [← tapeObserve_coverage, support_map] at run
      obtain ⟨out, ran, rfl⟩ := run
      exact bounded t out ran)

open private AdvanceMark from ShrincsGolfCandidate.F5_2871.SecAdvance in
variable (tgt) in
noncomputable def advanceTrack
    (q : SecAdvance.TapeSpec.Domain) (x : SecAdvance.TapeSpec.Range q) (s : SecAdvance.State)
    (ghost : List Query × Bool) : List Query × Bool := by
  classical
  exact (ghost.1 ++ SecCoverage.probes q, ghost.2 || decide ((AdvanceMark tgt) s q x))

def advanceView {α : Type} (ghost : List Query × Bool) (out : TapeObservation α) :
    α × SecAdvance.State × (List Query × Bool) :=
  (out.coverage.value, out.coverage.state.1, ghost.1 ++ out.coverage.calls, ghost.2 || out.advanced)

variable (tgt) in
noncomputable def trackAdvance {α : Type} (p : OracleComp SecAdvance.TapeSpec α)
    (s : SecCoverage.TapeState) (ghost : List Query × Bool) :
    ProbComp (α × SecAdvance.State × (List Query × Bool)) :=
  (fun z : α × (SecAdvance.State × (List Query × Bool) × List Row) => (z.1, z.2.1, z.2.2.1)) <$>
    (simulateQ ((SecAdvance.trackedHandler tgt) (advanceTrack tgt)) p).run (s.1, ghost, s.2)

theorem trackAdvance_step (q : SecAdvance.TapeSpec.Domain)
    (s : SecCoverage.TapeState) (ghost : List Query × Bool) :
    ((SecAdvance.trackedHandler tgt) (advanceTrack tgt) q).run (s.1, ghost, s.2) =
      (fun z : SecAdvance.TapeSpec.Range q × SecCoverage.TapeState =>
        (z.1, z.2.1, (advanceTrack tgt) q z.1 s.1 ghost, z.2.2)) <$> (SecCoverage.step tgt) q s := by
  cases q <;> rfl

open private AdvanceMark from ShrincsGolfCandidate.F5_2871.SecAdvance in
theorem tapeObserve_advance {α : Type} (history : List HMsgDecoded)
    (p : OracleComp SecAdvance.TapeSpec α) (s : SecCoverage.TapeState) (ghost : List Query × Bool) :
    advanceView ghost <$> (tapeObserve tgt) history p s = (trackAdvance tgt) p s ghost := by
  classical
  induction p using OracleComp.inductionOn generalizing s ghost with
  | pure x =>
    simp only [tapeObserve, construct_pure, trackAdvance, simulateQ_pure, StateT.run_pure, map_pure,
      advanceView, List.append_nil, Bool.or_false]
  | query_bind q k ih =>
    simp only [tapeObserve, construct_query_bind, trackAdvance, run_simulateQ_query_bind,
      trackAdvance_step, bind_map_left, map_bind, Functor.map_map]
    apply bind_congr
    intro x
    refine Eq.trans ?_ (ih x.1 x.2 ((advanceTrack tgt) q x.1 s.1 ghost))
    congr 1
    funext z
    simp only [advanceView, advanceTrack, SecCoverage.record, List.append_assoc,
      Bool.or_assoc]

theorem tapeObserve_advance_presample {α : Type} (program : OracleComp SecAdvance.TapeSpec α)
    (state : SecAdvance.State) (history : List Row → List HMsgDecoded) (n : Nat) :
    𝒮[SecAdvance.sample n >>= fun t =>
      advanceView ([], false) <$> (tapeObserve tgt) (history t) program (state, t)] =
        𝒮[(trackAdvance tgt) program (state, []) ([], false)] := by
  simp only [tapeObserve_advance]
  exact SecAdvance.tracked_presample (advanceTrack tgt) program state ([], false) n

theorem trackAdvance_step_empty (q : SecAdvance.TapeSpec.Domain)
    (s : SecAdvance.State) (ghost : List Query × Bool) :
    ((SecAdvance.trackedHandler tgt) (advanceTrack tgt) q).run (s, ghost, []) =
      (fun z : SecAdvance.TapeSpec.Range q × SecAdvance.State =>
        (z.1, z.2, (advanceTrack tgt) q z.1 s ghost, [])) <$> ((SecAdvance.programmed tgt) q).run s := by
  cases q with
  | inl w =>
    simp only [SecAdvance.trackedHandler, SecAdvance.programmed, StateT.run, Functor.map_map]
    rfl
  | inr m =>
    cases assigned : s.signed m <;>
      simp only [SecAdvance.trackedHandler, SecAdvance.programmed, StateT.run, SecAdvance.signFrom,
        assigned, Functor.map_map, map_pure]

open private AdvanceMark advanceObserved_query probes from ShrincsGolfCandidate.F5_2871.SecAdvance in
theorem trackAdvance_empty {α : Type} (p : OracleComp SecAdvance.TapeSpec α)
    (s : SecAdvance.State) (ghost : List Query × Bool) :
    (trackAdvance tgt) p (s, []) ghost =
      (fun z : SecAdvance.AdvanceObserved α => (z.output, z.state, ghost.1 ++ z.calls, ghost.2 || z.hit)) <$>
        (SecAdvance.advanceObserved tgt) p s := by
  classical
  induction p using OracleComp.inductionOn generalizing s ghost with
  | pure x =>
    simp only [trackAdvance, SecAdvance.advanceObserved, construct_pure, simulateQ_pure, StateT.run_pure,
      map_pure, List.append_nil, Bool.or_false]
  | query_bind q k ih =>
    simp only [trackAdvance, run_simulateQ_query_bind, trackAdvance_step_empty, advanceObserved_query,
      bind_map_left, map_bind, Functor.map_map]
    apply bind_congr
    intro x
    refine (ih x.1 x.2 ((advanceTrack tgt) q x.1 s ghost)).trans ?_
    congr 1
    funext z
    have same : SecCoverage.probes q = probes q := by rcases q with (⟨_ | _⟩ | _) <;> rfl
    simp only [advanceTrack, same, List.append_assoc, Bool.or_assoc]

open private same_mean expectedValue_map from ShrincsGolfCandidate.F5_2871.BlindCore in
theorem tapeObserve_advance_bound {α : Type} (program : OracleComp SecAdvance.TapeSpec α)
    (history : List Row → List HMsgDecoded) (n : Nat) :
    let p := SecAdvance.sample n >>= fun t => (tapeObserve tgt) (history t) program (SecAdvance.initial, t)
    Pr[fun z => z.advanced = true | p] ≤
      expectedValue p (fun z => (z.coverage.calls.map SecAdvance.advanceRate).sum) := by
  intro p
  let project : SecAdvance.AdvanceObserved α → α × SecAdvance.State × (List Query × Bool) :=
    fun z => (z.output, z.state, z.calls, z.hit)
  let observed := (SecAdvance.advanceObserved tgt) program SecAdvance.initial
  have law : 𝒮[advanceView ([], false) <$> p] = 𝒮[project <$> observed] := by
    rw [show p = (SecAdvance.sample n >>= fun t =>
      (tapeObserve tgt) (history t) program (SecAdvance.initial, t)) from rfl, map_bind,
      tapeObserve_advance_presample, trackAdvance_empty]
    simp only [project, observed, List.nil_append, Bool.false_or]
  have marks :
      Pr[fun z => z.advanced = true | p] = Pr[fun z => z.hit = true | observed] := by
    have same := congrArg (fun m => Pr[fun z : α × SecAdvance.State × (List Query × Bool) =>
      z.2.2.2 = true | m]) law
    rw [probEvent_evalSPMF, probEvent_evalSPMF, probEvent_map, probEvent_map] at same
    exact same
  rw [marks]
  refine (SecAdvance.advance_monitor_bound program).trans_eq ?_
  have fees := same_mean law
    (fun z : α × SecAdvance.State × (List Query × Bool) => (z.2.2.1.map SecAdvance.advanceRate).sum)
  simpa only [expectedValue_map, advanceView, List.nil_append, project] using fees.symm

theorem planted_bound_of_monitor (layout : Layout) (image : Program → Riscv.Image)
    {α : Type} (a : F5Adversary) (residual : Finset Query)
    (Q : Nat) (enough : KEYGEN_CALLS ≤ Q) (small : Q < 2 ^ 127)
    (p : ProbComp α) (qs : α → List Query)
    (key advance coverage binding : α → Prop)
    (transfer : Pr[CutWin Won Q | plantedRun layout image a residual] ≤
      Pr[fun z => ((key z ∨ advance z) ∨ binding z) ∨ coverage z | p])
    (bounded : ∀ z ∈ support p, (qs z).length ≤ Q - KEYGEN_CALLS)
    (hk : Pr[key | p] ≤ expectedValue p (fun z => ((qs z).map Security.keyRate).sum))
    (ha : Pr[advance | p] ≤ expectedValue p (fun z => ((qs z).map SecAdvance.advanceRate).sum))
    (hb : Pr[binding | p] ≤ expectedValue p (fun z => ((qs z).map Security.bindingRate).sum))
    (hc : Pr[coverage | p] ≤ (Q : ENNReal) * Rates.rLo) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q |
      SecTransfer.idealExperiment (f5Sub layout image) Security.entries a (addedQueries a residual)] ≤
    (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  rw [idealExperiment_planted]
  exact transfer.trans (Security.trace_risk_bound_precise p qs Q enough small bounded
    key advance coverage binding hk ha hb hc)

end ShrincsGolfCandidate.F5_2871.SecFinish
