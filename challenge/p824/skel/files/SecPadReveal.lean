import ShrincsGolfCandidate.M167_2832.SecPadLaw

/-! A cell of the product is either one ordinary value or one complete local
block. The base cache and the list of checks belong to the caller; changing a
mask here cannot change the mask inside an earlier check. -/

namespace ShrincsGolfCandidate.M167_2832.SecProjO2

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open Wire BgsCode WotsCode Scheme SecTransfer SecCircuit SecFrame SecDisclosed SecOverlay SecDetached
open scoped ENNReal

noncomputable section
open Classical
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

abbrev SignedWords := WotsLeaf → Option (Nat × WotsDigits)
abbrev RecordFamily := (k : TreeKey) → PadRecord k

def topKeyO : TreeKey := ⟨3,0⟩

/-- Partial inverse on actual physical sites (no enumeration of addresses). -/
def locate (s : Site) : Option (TreeKeyZ × Fin 11) :=
  if h : ∃ p : TreeKeyZ × Fin 11, blockAddress p.1 p.2 = s then some h.choose else none

theorem locate_spec {s b i} (h : locate s = some (b,i)) : blockAddress b i = s := sorry

theorem blockAddress_injective : Function.Injective (fun p : TreeKeyZ × Fin 11 => blockAddress p.1 p.2) := sorry

theorem locate_block (b : TreeKeyZ) (i : Fin 11) : locate (blockAddress b i) = some (b,i) := sorry

inductive Component where
  | seed (s : Seed)
  | site (s : Site)
  | block (b : TreeKeyZ)
  deriving DecidableEq

def Cell : Component → Type
  | .seed _ => BitVec 128
  | .site _ => BitVec 256
  | .block b => Option (LowerBlock b)

def cellDraw : (c : Component) → ProbComp (Cell c)
  | .seed _ => $ᵗ BitVec 128
  | .site _ => $ᵗ BitVec 256
  | .block b => blockDraw b >>= fun B => pure (some B)

abbrev Cells := (c : Component) → Cell c

local instance : Fintype TreeKeyZ := Fintype.ofFinite _

def components (D : Finset Query) : List Component :=
  ((listSeed D).map Component.seed ++
    ((listSite D).filter fun s => (locate s).isNone).map Component.site ++
    ((Finset.univ : Finset TreeKeyZ).toList.map Component.block)).toFinset.toList

theorem components_nodup (D : Finset Query) : (components D).Nodup := sorry

/-- The digest-indexed SPEC mask and the signed-leaf mask used by the
disclosure lemmas agree on lower keys of a consistent history. -/
theorem opened_iff_signedTree {sd : List GoodDigest} {sw : SignedWords}
    (hc : SignedConsistent sd sw) (b : TreeKeyZ) : opened sd b.val ↔ Opened sw b := sorry

def visibleCell (sd : List GoodDigest) (sw : SignedWords) : Component → Prop
  | .seed s => DisclosedZ sd sw (.inl s)
  | .site s => DisclosedZ sd sw (.inr s)
  | .block b => opened sd b.val

def hiddenCells (D : Finset Query) (sd : List GoodDigest) (sw : SignedWords) :=
  (components D).filter fun c => !decide (visibleCell sd sw c)

def siteWord (f : Cells) (s : Site) : BitVec 256 :=
  match locate s with
  | none => f (.site s)
  | some (b,i) => ((f (.block b)).map fun B => B.raw i).getD 0

def ordinary (f : Cells) : CircuitVals := ⟨fun s => f (.seed s),siteWord f⟩

structure VisibleZ where
  top : PadRecord topKeyO
  cells : Cells

def VisibleZ.low (v : VisibleZ) (b : TreeKeyZ) : Option (PadRecord b.val) :=
  (v.cells (.block b)).map LowerBlock.toPadRecord
def VisibleZ.v (v : VisibleZ) : CircuitVals := ordinary v.cells

/-- Words at unused singleton indices have no significance. Unsearched keys
have the empty dictionary; their consumers always use the ordinary label. -/
def inactiveRecord (k : TreeKey) : PadRecord k :=
  ⟨⟨0,fun _ => 0,fun _ => 0⟩,[],.found ⟨0,fun _ => 0⟩⟩

def records (top : PadRecord topKeyO) (f : Cells) : RecordFamily := fun k =>
  if ht : k = topKeyO then ht.symm ▸ top else
  if h : ∃ b : TreeKeyZ, b.val = k then
    h.choose_spec ▸ (((f (.block h.choose)).map LowerBlock.toPadRecord).getD (inactiveRecord h.choose.val))
  else inactiveRecord k

theorem records_low (top : PadRecord topKeyO) (f : Cells) (b : TreeKeyZ) :
    records top f b.val = ((f (.block b)).map LowerBlock.toPadRecord).getD (inactiveRecord b.val) := sorry

structure CoreZ where
  sk : SecretKey
  v : CircuitVals
  record : RecordFamily

abbrev CoreZ.f (c : CoreZ) := c.record

def complete (top : PadRecord topKeyO) (f : Cells) (sk : SecretKey) : CoreZ :=
  ⟨sk,ordinary f,records top f⟩

abbrev Slots := Label ⊕ TreeKey

/-- Physical ownership, including the synthetic root. Only reachable packed
    lower prefixes have a stopped scan; all other sites remain singletons. -/
noncomputable def blockOwnerZ : Site → Option TreeKey
  | .htH l tr h idx => by
      classical
      exact if (l.val = 3 ∧ topPublic h.val idx.val) ∨
          (l.val ≠ 3 ∧ padEnabled l.val = true ∧
            (∃ pos : HTPos, htTree l.val (htPosToNat pos) = tr.val) ∧
            lowPublic h.val idx.val) then some ⟨l, tr⟩ else none
  | _ => none

namespace Basis

abbrev Value : Slots → Type
  | .inl (.inl _) => BitVec 128
  | .inl (.inr _) => BitVec 256
  | .inr k => (Site → BitVec 256) × PadRecord k

abbrev Partial := (i : Slots) → Option (Value i)

end Basis

/-- Read a view at its disclosure mask. A grouped raw is exposed only in
the slot for its physical tree, and is zero outside that tree. -/
def viewCellZ (sd : List GoodDigest) (sw : SignedWords) (v : VisibleZ) : Basis.Partial
  | .inl (.inl s) => if DisclosedZ sd sw (.inl s) then some (v.cells (.seed s)) else none
  | .inl (.inr s) =>
    if blockOwnerZ s = none ∧ DisclosedZ sd sw (.inr s) then some (v.cells (.site s)) else none
  | .inr k =>
    if opened sd k then
      let a := fun s => if blockOwnerZ s = some k then siteWord v.cells s else 0
      some (a, records v.top v.cells k)
    else none

/-- A packed lower slot contains the raw words and serialized stopped record.
Read back a supported history with exactly those observations, if one exists.
No draw is performed when constructing a view. -/
def viewOfCellsZ (sd : List GoodDigest) (sw : SignedWords) (u : Basis.Partial) : VisibleZ where
  top := ((u (.inr topKeyO)).map Prod.snd).getD (SecOverlay.emptyForest topKeyO)
  cells := fun
    | .seed s => if DisclosedZ sd sw (.inl s) then (u (.inl (.inl s))).getD 0 else 0#128
    | .site s =>
      match blockOwnerZ s with
      | none => if DisclosedZ sd sw (.inr s) then (u (.inl (.inr s))).getD 0 else 0#256
      | some k => if opened sd k then ((u (.inr k)).map fun ar => ar.1 s).getD 0#256 else 0#256
    | .block b =>
      if opened sd b.val then (u (.inr b.val)).bind fun ar =>
        if h : ∃ B : LowerBlock b, B ∈ support (blockDraw b) ∧ B.toPadRecord = ar.2 ∧
            ∀ i, B.raw i = ar.1 (blockAddress b i) then some h.choose else none
      else none

def sampleRemZ (D : Finset Query) (sd : List GoodDigest) (sw : SignedWords) (v0 : VisibleZ) :
    ProbComp CoreZ := do
  let f ← PadTable.drawOnto cellDraw (hiddenCells D sd sw) v0.cells
  let sk ← $ᵗ SecretKey
  return complete v0.top f sk

@[simp] theorem probFailure_sampleRemZ (D sd sw v0) : Pr[⊥ | sampleRemZ D sd sw v0] = 0 := sorry

/-- These are ordinary operands of the unmodified full-root site, including
the right half of trial zero. Their raw words come from this very component. -/
theorem records_halves (top : PadRecord topKeyO) (f : Cells) (b : TreeKeyZ) :
    (parents (rootSite b)).map (labelNode (ordinary f)) =
      [(records top f b.val).inputs.left,(records top f b.val).inputs.basePath (Fin.last _)] := sorry

theorem sampleRemZ_halves {D sd sw v0 c} (b : TreeKeyZ) (h : c ∈ support (sampleRemZ D sd sw v0)) :
    (parents (rootSite b)).map (labelNode c.v) =
      [(c.record b.val).inputs.left,(c.record b.val).inputs.basePath (Fin.last _)] := sorry

/-- Top validity only mentions the initial public coordinates. The witness
certifies the cache, without imposing any restriction on a future completion. -/
def topPublicCell : Site → Prop
  | .htH l _ h i => l.val = 3 ∧ (7 ≤ h.val ∨ h.val = 6 ∧ i.val/2 = 1 ∨ h.val = 5 ∧ i.val/2 = 3)
  | _ => False

structure ViewOK (sd : List GoodDigest) (sw : SignedWords) (v0 : VisibleZ) : Prop where
  low_iff : ∀ b, (v0.cells (.block b)).isSome = true ↔ opened sd b.val
  valid : ∀ b B, v0.cells (.block b) = some B → B ∈ support (blockDraw b)
  top_valid : ∃ (D : Finset Query) (sk : SecretKey) (ω : FullSecrets M_FTS SecPatch.M_WOTS),
    ContainsRepsZ D ∧ ω ∈ support (sampleFullSecretsForSkZ M_FTS SecPatch.M_WOTS D sk) ∧
    ω.record topKeyO = v0.top ∧ ∀ s, topPublicCell s → v0.cells (.site s) = ω.v.av s
  top_public : ∀ s, topPublicCell s → DisclosedZ sd sw (.inr s)

structure MaskLeZ (sd : List GoodDigest) (sw : SignedWords) (sd' : List GoodDigest) (sw' : SignedWords) : Prop where
  labels : ∀ u, DisclosedZ sd sw u → DisclosedZ sd' sw' u
  blocks : ∀ b : TreeKeyZ, opened sd b.val → opened sd' b.val

theorem MaskLeZ.cell {sd sw sd' sw'} (hm : MaskLeZ sd sw sd' sw') (c : Component) :
    visibleCell sd sw c → visibleCell sd' sw' c := sorry

def newlyVisible (D : Finset Query) (sd : List GoodDigest) (sw : SignedWords)
    (sd' : List GoodDigest) (sw' : SignedWords) :=
  (components D).filter fun i => decide (visibleCell sd' sw' i) && !decide (visibleCell sd sw i)

def revealPad (D : Finset Query) (sd : List GoodDigest) (sw : SignedWords)
    (sd' : List GoodDigest) (sw' : SignedWords) (v0 : VisibleZ) : ProbComp VisibleZ := do
  let f ← PadTable.drawOnto cellDraw (newlyVisible D sd sw sd' sw') v0.cells
  return ⟨v0.top,f⟩

abbrev revealZ := revealPad

theorem revealPad_sampleRem_law {D sd sw sd' sw' v0} (hm : MaskLeZ sd sw sd' sw') :
    𝒮[revealPad D sd sw sd' sw' v0 >>= fun v1 => sampleRemZ D sd' sw' v1] =
    𝒮[sampleRemZ D sd sw v0] := sorry

theorem reveal_sampleRem_lawZ {D sd sw sd' sw' v0} (hv : ViewOK sd sw v0)
    (hm : MaskLeZ sd sw sd' sw') :
    𝒮[revealZ D sd sw sd' sw' v0 >>= fun v1 => sampleRemZ D sd' sw' v1] =
    𝒮[sampleRemZ D sd sw v0] := sorry

private theorem new_cell {I : Type} {V : I → Type} [DecidableEq I] (m : (i : I) → ProbComp (V i))
    (L : List I) (f : (i : I) → V i) {i : I} (mem : i ∈ L) {g} (hg : g ∈ support (PadTable.drawOnto m L f)) :
    g i ∈ support (m i) := sorry

theorem revealPad_viewOK {D sd sw sd' sw' v0 v1} (hv : ViewOK sd sw v0)
    (hm : MaskLeZ sd sw sd' sw') (h : v1 ∈ support (revealPad D sd sw sd' sw' v0)) :
    ViewOK sd' sw' v1 := sorry

theorem revealPad_old {D sd sw sd' sw' v0 v1} (i : Component) (old : visibleCell sd sw i)
    (h : v1 ∈ support (revealPad D sd sw sd' sw' v0)) : v1.cells i = v0.cells i := sorry

theorem sampleRemZ_at_open {D sd sw v0 c} (hv : ViewOK sd sw v0) (b : TreeKeyZ)
    (old : opened sd b.val) (h : c ∈ support (sampleRemZ D sd sw v0)) :
    v0.low b = some (c.record b.val) := sorry

variable {α : Type}

theorem sampleRemZ_cells {D : Finset Query} {sd : List GoodDigest} {sw : SignedWords} {v0 : VisibleZ} (k : Cells → ProbComp α) :
    𝒮[PadTable.drawOnto cellDraw (hiddenCells D sd sw) v0.cells >>= fun f =>
      ($ᵗ SecretKey : ProbComp SecretKey) >>= fun _ => k f] =
    𝒮[PadTable.drawOnto cellDraw (hiddenCells D sd sw) v0.cells >>= k] := sorry

theorem sampleRemZ_sk {D : Finset Query} {sd : List GoodDigest} {sw : SignedWords} {v0 : VisibleZ} (P : SecretKey → Prop) :
    Pr[fun c => P c.sk | sampleRemZ D sd sw v0] = Pr[P | ($ᵗ SecretKey : ProbComp SecretKey)] := sorry

private theorem cells_event {D sd sw} {v0 : VisibleZ} (P : CoreZ → Prop) (E : Cells → Prop)
    (h : ∀ f sk, P (complete v0.top f sk) ↔ E f) :
    Pr[P | sampleRemZ D sd sw v0] =
      Pr[E | PadTable.drawOnto cellDraw (hiddenCells D sd sw) v0.cells] := sorry

def onlyRecord {b : TreeKeyZ} (opt : Option (LowerBlock b)) : PadRecord b.val :=
  (opt.map LowerBlock.toPadRecord).getD (inactiveRecord b.val)

theorem sampleRemZ_block {D : Finset Query} {sd : List GoodDigest} {sw : SignedWords} {v0 : VisibleZ} (b : TreeKeyZ) (hidden : ¬ opened sd b.val)
    (P : PadRecord b.val → Prop) :
    Pr[fun c => P (c.record b.val) | sampleRemZ D sd sw v0] =
      Pr[fun B => P B.toPadRecord | blockDraw b] := sorry

theorem hidden_input_hit_le {D : Finset Query} {sd : List GoodDigest} {sw : SignedWords} {v0 : VisibleZ} (b : TreeKeyZ) (h : ¬ opened sd b.val)
    (j : Fin 4) (s z : Node) :
    Pr[fun c => (recordReplay (c.record b.val) (joinZ b.val (Fin.cast (lower_joins b).symm j) s z)).isSome = true |
        sampleRemZ D sd sw v0] ≤ 32768*mA*mA := sorry

theorem hidden_pair_hit_le {D : Finset Query} {sd : List GoodDigest} {sw : SignedWords} {v0 : VisibleZ} (b : TreeKeyZ) (h : ¬ opened sd b.val) (s z : Node) :
    Pr[fun c => selectedOrZero (c.record b.val) = (s,z) | sampleRemZ D sd sw v0] ≤ 256*mA*mA := sorry

theorem hidden_pair_trials_le {D : Finset Query} {sd : List GoodDigest} {sw : SignedWords} {v0 : VisibleZ} (b : TreeKeyZ) (h : ¬ opened sd b.val) (s z : Node) :
    Pr[fun c => selectedOrZero (c.record b.val) = (s,z) | sampleRemZ D sd sw v0] ≤ 32768*mA*mA := sorry

/-- Two different components in a dependent product. The draws may have
different types. Only the order of independent draws is exchanged. -/
private theorem product_one {I : Type} {V : I → Type} [DecidableEq I]
    (m : (i : I) → ProbComp (V i)) (L : List I) (f : (i : I) → V i)
    {i : I} (hi : i ∈ L) (k : V i → ProbComp α) :
    𝒮[PadTable.drawOnto m L f >>= fun g => k (g i)] = 𝒮[m i >>= k] := sorry

private theorem product_two {I : Type} {V : I → Type} [DecidableEq I]
    (m : (i : I) → ProbComp (V i)) (L : List I) (f : (i : I) → V i)
    {i j : I} (hi : i ∈ L) (hj : j ∈ L) (ne : i ≠ j) (k : V i → V j → ProbComp α) :
    𝒮[PadTable.drawOnto m L f >>= fun g => k (g i) (g j)] =
      𝒮[m i >>= fun a => m j >>= k a] := sorry

structure Probe where
  key : Component
  read : Cell key → Node

def slotWord {b : TreeKeyZ} (j : Fin 11) (o : Option (LowerBlock b)) : BitVec 256 :=
  (o.map fun B => B.raw j).getD 0

def probe : Label → Probe
  | .inl s => ⟨.seed s, seedNode⟩
  | .inr s => match locate s with
    | none => ⟨.site s,siteRed s⟩
    | some (b,j) => ⟨.block b,fun o => siteRed s (slotWord j o)⟩

def labelDraw : Label → ProbComp Node
  | .inl _ => ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun x => pure (seedNode x)
  | .inr s => PadTable.wordDraw >>= fun x => pure (siteRed s x)

theorem probe_read (u : Label) (f : Cells) : (probe u).read (f (probe u).key) = labelNode (ordinary f) u := sorry

theorem probe_mem {D sd sw} (hd : ContainsRepsZ D) (hc : SignedConsistent sd sw) {u : Label}
    (hidden : ¬ DisclosedZ sd sw u) : (probe u).key ∈ hiddenCells D sd sw := sorry

private theorem block_one (b : TreeKeyZ) (i : Fin 11) (k : BitVec 256 → ProbComp α) :
    𝒮[cellDraw (.block b) >>= fun o => k (slotWord i o)] = 𝒮[PadTable.wordDraw >>= k] := sorry

private theorem block_two (b : TreeKeyZ) (i j : Fin 11) (ne : i ≠ j)
    (k : BitVec 256 → BitVec 256 → ProbComp α) :
    𝒮[cellDraw (.block b) >>= fun o => k (slotWord i o) (slotWord j o)] =
    𝒮[PadTable.wordDraw >>= fun x => PadTable.wordDraw >>= k x] := sorry

private theorem probe_law (u : Label) (k : Node → ProbComp α) :
    𝒮[cellDraw (probe u).key >>= fun c => k ((probe u).read c)] = 𝒮[labelDraw u >>= k] := sorry

theorem one_label_law {D : Finset Query} {sd : List GoodDigest} {sw : SignedWords} {v0 : VisibleZ} (hd : ContainsRepsZ D) (hc : SignedConsistent sd sw)
    {u : Label} (hu : ¬ DisclosedZ sd sw u) :
    𝒮[sampleRemZ D sd sw v0 >>= fun c => pure (labelNode c.v u)] = 𝒮[labelDraw u] := sorry

theorem two_labels_law {D : Finset Query} {sd : List GoodDigest} {sw : SignedWords} {v0 : VisibleZ} (hd : ContainsRepsZ D) (hc : SignedConsistent sd sw)
    {u v : Label} (hn : u ≠ v) (hu : ¬ DisclosedZ sd sw u) (hv : ¬ DisclosedZ sd sw v) :
    𝒮[sampleRemZ D sd sw v0 >>= fun c => pure (labelNode c.v u,labelNode c.v v)] =
    𝒮[labelDraw u >>= fun x => labelDraw v >>= fun y => pure (x,y)] := sorry

end
end ShrincsGolfCandidate.M167_2832.SecProjO2

namespace ShrincsGolfCandidate.M167_2832.SecCircuit
export ShrincsGolfCandidate.M167_2832.SecProjO2
  (revealPad revealPad_sampleRem_law hidden_input_hit_le hidden_pair_hit_le)
end ShrincsGolfCandidate.M167_2832.SecCircuit
