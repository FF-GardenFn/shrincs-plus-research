import ShrincsGolfCandidate.M167_2832.SecProjO2Site
import ShrincsGolfCandidate.M167_2832.SecPadTableProd

/-!
# `M167_2832` Lazy-Secret `revealStep` Tower Law & `H_msg`/`baseO` Factoring (`SecProjO2Factor.lean`)

Zero dependency on `Bgs4.Scheme`. Provides:
1. `vAgreeOn`, `selectedCarry_congr`, `prSearch_congr`, `allowedAns_congr_disclosed`,
   and `canonicalParsedSig_congr_disclosed`.
2. `revealStep`, `initReveal`, `reveal_sampleRem_law`, `vAgreeOn_of_mem_support_sampleRem`,
   and `sampleFullSecrets_factor`.
3. `detachedFinalPure`, `tableDraw_split_H`, and `detachedWinSt_eq_factor` (factoring `H_msg`
   and lazy-reveal secrets out of `detachedWinSt Q adv`).
-/

namespace ShrincsGolfCandidate.M167_2832.SecProjO2

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Budgets (M167Sizes tableDraw extend idealProgram)
open ShrincsGolfCandidate.M167_2832.SecTransfer
open ShrincsGolfCandidate.M167_2832.SecCircuit hiding M_WOTS htSearchCap htSearchCap_le htSearchCap_M_WOTS M_WOTS_le_pow24
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.SecHonest
open ShrincsGolfCandidate.M167_2832.SecDisclosed
open ShrincsGolfCandidate.M167_2832.SecPatch
open ShrincsGolfCandidate.M167_2832.SecOverlay
open ShrincsGolfCandidate.M167_2832.SecSignSecrets
open ShrincsGolfCandidate.M167_2832.SecExtract (queriedOn)
open ShrincsGolfCandidate.M167_2832.SecDetached
open scoped BigOperators ENNReal

noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
set_option linter.constructorNameAsVariable false

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_WOTS sampleVec firstSome overlaySearchAux patchAt
attribute [local irreducible] SecDetached.plantedSig canonicalParsedSigZ encodeCompactSig mkParsedSig SecOverlay.fullOverlay
attribute [local irreducible] decodeHMsgTarget encodeGoodHMsgCarry decodeHWots0 decodeHWotsTarget decodeHWotsCarry
attribute [local irreducible] wireHMsg rAt rOfAns l3CarryOf l3CarryWith plantedWots
attribute [local irreducible] SecDetached.prSearch signSearch searchPadM padNonzeroM recordFromZ

/-- Agreement of two `CircuitVals` on every label satisfying predicate `P`. -/
def vAgreeOn (P : Label → Prop) (v₁ v₂ : CircuitVals) : Prop :=
  (∀ s, P (.inl s) → v₁.sv s = v₂.sv s) ∧ (∀ s, P (.inr s) → v₁.av s = v₂.av s)

theorem labelNode_congr_of_vAgreeOn {P : Label → Prop} {v₁ v₂ : CircuitVals}
    (hv : vAgreeOn P v₁ v₂) {u : Label} (hu : P u) : labelNode v₁ u = labelNode v₂ u := sorry

theorem l3CarryOf_congr_of_vAgreeOn {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {v₁ v₂ : CircuitVals} (hv : vAgreeOn (DisclosedZ sd sw) v₁ v₂) :
    l3CarryOf v₁ = l3CarryOf v₂ := sorry

/-! ### A finite product of whole structural components

A slot is either an ordinary label or a physical tree. At a grouped site the
singleton is inert: `blockOwnerZ` redirects its raw read to the tree slot.
The latter contains the ordinary boundary raws (including trial zero and the
reserved root word) and **one stopped record**. Only its stopped rows can be
replayed. The key itself is never a slot disclosed by a signature. -/

abbrev Words := WotsLeaf → Option (Nat × WotsDigits)
abbrev Records := (k : TreeKey) → PadRecord k
private theorem opened_of_grouped_site {sd sw} (hc : SignedConsistent sd sw) {s : Site} {k : TreeKey}
    (ho : blockOwnerZ s = some k) (hd : DisclosedZ sd sw (.inr s)) : opened sd k := sorry

private theorem disclosed_htH_pathZ {sd : List GoodDigest} {sw : Words} {l : Fin D_LAYERS} {tr : Fin (2 ^ htTreeBits l.val)}
    {h : Fin (htHeight l.val)} {i : Fin (2 ^ (htHeight l.val - 1 - h.val))}
    (hp : ∃ lf : Fin (2 ^ htHeight l.val), (sw ⟨l,tr,lf⟩).isSome ∧
      (lf.val / 2 ^ (h.val + 1) = i.val ∨
        (h.val + 1 < htHeight l.val ∧ siblingIdx (lf.val / 2 ^ (h.val + 1)) = i.val))) :
    DisclosedZ sd sw (.inr (.htH l tr h i)) := sorry

namespace Basis

abbrev Table := (i : Slots) → Value i

def emptyRecord (k : TreeKey) : PadRecord k :=
  ⟨⟨0, fun _ => 0, fun _ => 0⟩, [], .exhausted⟩

def zero : Table
  | .inl (.inl _) => 0
  | .inl (.inr _) => 0
  | .inr k => (fun _ => 0, emptyRecord k)

def vals (f : Table) : CircuitVals where
  sv s := f (.inl (.inl s))
  av s := match blockOwnerZ s with
    | none => f (.inl (.inr s))
    | some k => (f (.inr k)).1 s

def records (f : Table) : Records := fun k => (f (.inr k)).2

def core (sk : SecretKey) (f : Table) : CoreZ :=
  { sk := sk, v := vals f, record := records f }

def cells (sd : List GoodDigest) (sw : Words) (v : VisibleZ) : Partial := viewCellZ sd sw v

def defaults (u : Partial) : Table := fun i => (u i).getD (zero i)

def visibleTable (sd : List GoodDigest) (sw : Words) (v : VisibleZ) : Table :=
  defaults (cells sd sw v)

def preview (sd : List GoodDigest) (sw : Words) (v : VisibleZ) : CoreZ :=
  core 0 (visibleTable sd sw v)

def initialCore (v : VisibleZ) : CoreZ := preview [] (fun _ => none) v

noncomputable def keys : List Slots := by
  letI : Finite Site := SecCircuit.finite_site
  letI : Finite Seed := SecCircuit.finite_seed
  exact (finsetUniv Slots).toList

theorem keys_nodup : keys.Nodup := sorry

theorem mem_keys (i : Slots) : i ∈ keys := sorry

abbrev RawValue : Slots → Type
  | .inl (.inl _) => BitVec 128
  | .inl (.inr _) => BitVec 256
  | .inr _ => Site → BitVec 256

def rawZero : (i : Slots) → RawValue i
  | .inl (.inl _) => 0
  | .inl (.inr _) => 0
  | .inr _ => fun _ => 0

noncomputable def rawDraw (D : Finset Query) : (i : Slots) → ProbComp (RawValue i)
  | .inl (.inl s) => by
      classical
      exact if s ∈ domSeed D then ($ᵗ BitVec 128) else pure 0
  | .inl (.inr s) => by
      classical
      exact if blockOwnerZ s = none ∧ s ∈ domSite D then ($ᵗ BitVec 256) else pure 0
  | .inr k => by
      classical
      exact sampleFn ((listSite D).filter (fun s => decide (blockOwnerZ s = some k))) 0
        ($ᵗ BitVec 256 : ProbComp (BitVec 256))

theorem raw_block_off_owner (D : Finset Query) (k : TreeKey) {a : Site → BitVec 256}
    (ha : a ∈ support (rawDraw D (.inr k))) {s : Site} (hs : blockOwnerZ s ≠ some k) :
    a s = 0 := sorry

/-- A conditional scan sees exactly its own ordinary raws. An unreached or
    disabled tree has the constant inert kernel. The reserved root raw is
    independent of the scan, and remains part of the returned block. -/
noncomputable def attach : (i : Slots) → RawValue i → ProbComp (Value i)
  | .inl (.inl _), a => pure a
  | .inl (.inr _), a => pure a
  | .inr k, a => recordFromZ k a >>= fun r => pure (a, r)

noncomputable def draw (D : Finset Query) (i : Slots) : ProbComp (Value i) :=
  rawDraw D i >>= attach i

/-- Draw all raw blocks, then append each block's conditional record. This
    has the joint law of drawing raw and record together, once per key.
    The kernel at the head can cross the tail raw draw only because that
    key does not occur in the tail. -/
private theorem stage {I : Type} [DecidableEq I] {A B : I → Type} {C : Type}
    (m : (i : I) → ProbComp (A i)) (n : (i : I) → A i → ProbComp (B i))
    (L : List I) (nd : L.Nodup) (a0 : (i : I) → A i) (b0 : (i : I) → B i)
    (k : ((i : I) → B i) → ProbComp C) :
    𝒮[PadTable.drawOnto (fun i => m i >>= n i) L b0 >>= k] =
    𝒮[PadTable.drawOnto m L a0 >>= fun f =>
      PadTable.drawOnto (fun i => n i (f i)) L b0 >>= k] := sorry

noncomputable def storeDraw (D : Finset Query) (i : Slots) : ProbComp (Option (Value i)) :=
  draw D i >>= fun a => pure (some a)

def shown (sd : List GoodDigest) (sw : Words) : Slots → Prop
  | .inl (.inl s) => DisclosedZ sd sw (.inl s)
  | .inl (.inr s) => blockOwnerZ s = none ∧ DisclosedZ sd sw (.inr s)
  | .inr k => opened sd k

noncomputable def mask (sd : List GoodDigest) (sw : Words) (i : Slots) : Bool := by
  classical exact decide (shown sd sw i)

def Good : (i : Slots) → Value i → Prop
  | .inl _, _ => True
  | .inr k, (a, r) => validBlockZ k a r ∧ ∀ s, blockOwnerZ s ≠ some k → a s = 0

private theorem good_draw (D : Finset Query) (i : Slots) {x : Value i}
    (h : x ∈ support (draw D i)) : Good i x := sorry

/-- Commuting a coordinatewise readout with installation. No field of a
    stopped block is inspected, and no decidable equality on records is used. -/
private theorem project_draw {I : Type} [DecidableEq I] {U V : I → Type}
    (m : (i : I) → ProbComp (U i)) (n : (i : I) → ProbComp (V i))
    (p : (i : I) → U i → V i)
    (hm : ∀ i, 𝒮[m i >>= fun x => pure (p i x)] = 𝒮[n i])
    (L : List I) (v : (i : I) → U i) :
    𝒮[PadTable.drawOnto m L v >>= fun f => pure (fun i => p i (f i))] =
      𝒮[PadTable.drawOnto n L (fun i => p i (v i))] := sorry

theorem defaults_draw (D : Finset Query) (L : List Slots) (v : Partial) :
    𝒮[PadTable.drawOnto (storeDraw D) L v >>= fun w => pure (defaults w)] =
    𝒮[PadTable.drawOnto (draw D) L (defaults v)] := sorry

/-- A sampled component is supported by its own kernel even when its raw
    coordinates and stopped dictionary are dependent. -/
private theorem installed {I : Type} [DecidableEq I] {V : I → Type}
    (m : (i : I) → ProbComp (V i)) (L : List I) (v : (i : I) → V i) {i : I}
    (hi : i ∈ L) {w} (hw : w ∈ support (PadTable.drawOnto m L v)) :
    w i ∈ support (m i) := sorry

def Ready (sd : List GoodDigest) (sw : Words) (u : Partial) : Prop :=
  ∀ i, if mask sd sw i then ∃ x, u i = some x ∧ Good i x else u i = none

/-- Only lawful partial tables are packed. In particular the top slot is
    present, so group 7 may use a mandatory (non-optional) top field. -/
private theorem view_spec {sd sw v} (hv : ViewOK sd sw v) :
    Ready sd sw (cells sd sw v) := sorry

private theorem read_pack {sd sw u} (h : Ready sd sw u) :
    cells sd sw (viewOfCellsZ sd sw u) = u := sorry

private theorem pack_ok {sd sw u} (h : Ready sd sw u) :
    ViewOK sd sw (viewOfCellsZ sd sw u) := sorry

noncomputable def install (sd : List GoodDigest) (sw : Words) (m : ProbComp Partial) :
    ProbComp VisibleZ := m >>= fun u => pure (viewOfCellsZ sd sw u)

private theorem installed_view {sd sw m v} (h : v ∈ support (install sd sw m)) :
    ∃ u ∈ support m, v = viewOfCellsZ sd sw u := sorry

private theorem install_reads (sd : List GoodDigest) (sw : Words) (m : ProbComp Partial)
    (valid : ∀ u ∈ support m, Ready sd sw u) :
    𝒮[install sd sw m >>= fun v => pure (visibleTable sd sw v)] =
    𝒮[m >>= fun u => pure (defaults u)] := sorry

private theorem transfer_view (D : Finset Query) (old new : Slots → Bool)
    (v : Partial) (oldOK : ∀ i, if old i then ∃ x, v i = some x ∧ Good i x else v i = none)
    (hm : ∀ i, old i = true → new i = true)
    {w : Partial} (hw : w ∈ support (PadTable.drawOnto (storeDraw D)
      (keys.filter (fun i => new i && !old i)) v)) :
    ∀ i, if new i then ∃ x, w i = some x ∧ Good i x else w i = none := sorry

end Basis

structure Basis.MaskLeZ (sd : List GoodDigest) (sw : Words) (sd' : List GoodDigest) (sw' : Words) : Prop where
  labels : ∀ u, DisclosedZ sd sw u → DisclosedZ sd' sw' u
  blocks : ∀ k, opened sd k → opened sd' k

theorem Basis.MaskLeZ.bits {sd sw sd' sw'} (h : Basis.MaskLeZ sd sw sd' sw') (i : Slots) :
    Basis.mask sd sw i = true → Basis.mask sd' sw' i = true := sorry

theorem maskLe_of_update {sd sw} (gd : GoodDigest) (cs : Fin D_LAYERS → Nat)
    (ws : Fin D_LAYERS → WotsDigits)
    (ha : ∀ l p, sw (wotsLeafOfPos l (htPosToFin gd.htPos)) = some p → p = (cs l, ws l)) :
    Basis.MaskLeZ sd sw (gd :: sd) (updateSw4 sw (htPosToFin gd.htPos) cs ws) := sorry

private noncomputable def newCells (D : Finset Query) (sd : List GoodDigest) (sw : Words)
    (sd' : List GoodDigest) (sw' : Words) (v0 : VisibleZ) : ProbComp Basis.Partial := by
  classical
  exact PadTable.drawOnto (Basis.storeDraw D)
    (Basis.keys.filter (fun i => Basis.mask sd' sw' i && !Basis.mask sd sw i)) (Basis.cells sd sw v0)

private noncomputable def initialCells (D : Finset Query) : ProbComp Basis.Partial := by
  classical
  exact PadTable.drawOnto (Basis.storeDraw D) (Basis.keys.filter (Basis.mask [] (fun _ => none)))
    (fun _ => none)

noncomputable def Basis.revealPad (D : Finset Query) (sd : List GoodDigest) (sw : Words)
    (sd' : List GoodDigest) (sw' : Words) (v0 : VisibleZ) : ProbComp VisibleZ :=
  Basis.install sd' sw' (newCells D sd sw sd' sw' v0)

noncomputable abbrev Basis.revealZ := Basis.revealPad
noncomputable abbrev revealStep := Basis.revealZ

noncomputable def initReveal (D : Finset Query) : ProbComp VisibleZ :=
  Basis.install [] (fun _ => none) (initialCells D)

private theorem newly_ready {D sd sw sd' sw' v0} (hv : ViewOK sd sw v0)
    (hm : Basis.MaskLeZ sd sw sd' sw') :
    ∀ u ∈ support (newCells D sd sw sd' sw' v0), Basis.Ready sd' sw' u := sorry

private theorem initial_ready {D} :
    ∀ u ∈ support (initialCells D), Basis.Ready [] (fun _ => none) u := sorry

theorem initReveal_ok {D v0} (h : v0 ∈ support (initReveal D)) : ViewOK [] (fun _ => none) v0 := sorry

theorem revealZ_viewOK {D sd sw sd' sw' v0 v1} (hv : ViewOK sd sw v0) (hm : Basis.MaskLeZ sd sw sd' sw')
    (h : v1 ∈ support (Basis.revealZ D sd sw sd' sw' v0)) : ViewOK sd' sw' v1 := sorry

/-- Reusing an opened tree preserves the entire previous raw/record pair. -/
theorem revealPad_keepsZ {D sd sw sd' sw' v0 v1} (hv : ViewOK sd sw v0)
    (hm : Basis.MaskLeZ sd sw sd' sw') (i : Slots) (hi : Basis.shown sd sw i)
    (hw : v1 ∈ support (Basis.revealZ D sd sw sd' sw' v0)) :
    Basis.cells sd' sw' v1 i = Basis.cells sd sw v0 i := sorry

private theorem swap_reveal_helper {α β γ δ : Type}
    (mSk : ProbComp α) (mS1 : ProbComp β) (mS2 : β → ProbComp β)
    (mA1 : ProbComp γ) (mA2 : γ → ProbComp γ) (f : α → β → γ → ProbComp δ) :
    𝒮[mS1 >>= fun s1 => mA1 >>= fun a1 => mSk >>= fun sk => mS2 s1 >>= fun s2 => mA2 a1 >>= fun a2 => f sk s2 a2] =
      𝒮[mSk >>= fun sk => (mS1 >>= mS2) >>= fun s2 => (mA1 >>= mA2) >>= fun a2 => f sk s2 a2] := sorry

private theorem swap_pair_out {α β γ δ ε ζ : Type}
    (m1 : ProbComp α) (m2 : ProbComp β) (m3 : ProbComp γ) (m4 : ProbComp δ) (m5 : ProbComp ε)
    (f : α → β → γ → δ → ε → ProbComp ζ) :
    𝒮[m1 >>= fun a => m2 >>= fun b => m3 >>= fun c => m4 >>= fun d => m5 >>= fun e => f a b c d e] =
      𝒮[m4 >>= fun d => m5 >>= fun e => m1 >>= fun a => m2 >>= fun b => m3 >>= fun c => f a b c d e] := sorry


private noncomputable def fill (D : Finset Query) (sd : List GoodDigest) (sw : Words)
    (v : VisibleZ) : ProbComp CoreZ := by
  classical
  exact PadTable.drawOnto (Basis.draw D) (Basis.keys.filter (fun i => !Basis.mask sd sw i))
    (Basis.visibleTable sd sw v) >>= fun f => ($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk =>
      pure (Basis.core sk f)

/-- Only a law is needed: the implementation may draw the key first or last,
    or visit the finite list in another order. -/
private theorem rem_form (D : Finset Query) (sd : List GoodDigest) (sw : Words) (v : VisibleZ) :
    𝒮[sampleRemZ D sd sw v] = 𝒮[fill D sd sw v] := sorry

private theorem fill_mem {α : Type} {m n : ProbComp α} (h : 𝒮[m] = 𝒮[n]) {x : α} :
    x ∈ support m ↔ x ∈ support n := sorry

theorem Basis.reveal_sampleRem_lawZ {D sd sw sd' sw' v0} (hv : ViewOK sd sw v0)
    (hm : Basis.MaskLeZ sd sw sd' sw') :
    𝒮[Basis.revealZ D sd sw sd' sw' v0 >>= fun v1 => sampleRemZ D sd' sw' v1] =
    𝒮[sampleRemZ D sd sw v0] := sorry

theorem Basis.revealPad_sampleRem_law {D sd sw sd' sw' v0} (hv : ViewOK sd sw v0)
    (hm : Basis.MaskLeZ sd sw sd' sw') :
    𝒮[Basis.revealPad D sd sw sd' sw' v0 >>= fun v1 => sampleRemZ D sd' sw' v1] =
    𝒮[sampleRemZ D sd sw v0] := sorry

theorem noFailureO {α : Type} (m : ProbComp α) : Pr[⊥ | m] = 0 := sorry

@[simp] theorem probFailure_revealStep (D sd sw sd' sw' v0) :
    Pr[⊥ | revealStep D sd sw sd' sw' v0] = 0 := sorry

def secrets {m n : Nat} (p : CoreZ) (salts : Message → BitVec 256)
    (ws : WotsLeaf → Fin n → BitVec 256) : FullSecrets m n :=
  { sk := p.sk, v := p.v, prfMsg := salts, wotsRaw := ws, record := p.record }

/-- Group 5 samples the raw structural table and appends the conditional
    record at each physical key. Commute those local kernels into their
    respective components before doing any mask split. -/
private theorem full_basis (D : Finset Query) (sk : SecretKey) :
    𝒮[sampleFullSecretsForSkZ M_FTS M_WOTS D sk] =
    𝒮[PadTable.drawOnto (Basis.draw D) Basis.keys Basis.zero >>= fun f =>
      sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun salts =>
      sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS) >>= fun ws =>
      pure (secrets (m := M_FTS) (Basis.core sk f) salts ws)] := sorry

private theorem init_fill (D : Finset Query) :
    𝒮[initReveal D >>= fun v0 => sampleRemZ D [] (fun _ => none) v0] =
      𝒮[PadTable.drawOnto (Basis.draw D) Basis.keys Basis.zero >>= fun f =>
        ($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => pure (Basis.core sk f)] := sorry

theorem sampleFullSecrets_factorZ (D : Finset Query) :
    𝒮[sampleFullSecrets M_FTS M_WOTS D] =
      𝒮[sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun salts =>
        sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS) >>= fun ws =>
        initReveal D >>= fun v0 => sampleRemZ D [] (fun _ => none) v0 >>= fun p =>
          pure (secrets (m := M_FTS) p salts ws)] := sorry

/-- Keep the reserved raw and the stopped record as separate objects. -/
def Basis.topKeyO : TreeKey := ⟨⟨3, by decide⟩, ⟨0, by decide⟩⟩

def topSpine (f : Records) : Option (PadSpine 3) :=
  match (f topKeyO).outcome with
  | .exhausted => none
  | .found w => some w

def selectedCarry (p : CoreZ) := l3CarryWith p.v (topSpine p.record)

structure Agrees (sd : List GoodDigest) (sw : Words) (p p₀ : CoreZ) : Prop where
  raws : vAgreeOn (DisclosedZ sd sw) p.v p₀.v
  pads : ∀ k, opened sd k → p.record k = p₀.record k

theorem agree_of_fill {D sd sw v0 p} (hc : SignedConsistent sd sw)
    (hp : p ∈ support (sampleRemZ D sd sw v0)) : Agrees sd sw p (Basis.preview sd sw v0) := sorry

theorem vAgreeOn_of_mem_support_sampleRem {D sd sw v0 p} (hc : SignedConsistent sd sw)
    (hp : p ∈ support (sampleRemZ D sd sw v0)) :
    vAgreeOn (DisclosedZ sd sw) p.v (Basis.preview sd sw v0).v := sorry

theorem Agrees.top {sd sw p p₀} (h : Agrees sd sw p p₀) :
    p.record topKeyO = p₀.record topKeyO := sorry

theorem selectedCarry_congr {sd sw p p₀} (h : Agrees sd sw p p₀) :
    selectedCarry p = selectedCarry p₀ := sorry

/-- Fixing the public selector and the two tapes fixes the program; hence it
    fixes both its result and its chronological tag-3 trace. -/
theorem search_before_open {m n : Nat} {sd sw p p₀} (h : Agrees sd sw p p₀)
    (salts : Message → BitVec 256) (ws : WotsLeaf → Fin n → BitVec 256)
    (msg : Message) (fuel i : Nat) :
    prSearchZ (secrets (m := m) p salts ws) msg fuel i =
    prSearchZ (secrets (m := m) p₀ salts ws) msg fuel i := sorry

theorem signSearch_before_open {sd sw p p₀} (h : Agrees sd sw p p₀)
    (salts : Message → BitVec 256) (ws : WotsLeaf → Fin M_WOTS → BitVec 256) (msg : Message) :
    signSearch (secrets (m := M_FTS) p salts ws) msg =
    signSearch (secrets (m := M_FTS) p₀ salts ws) msg := sorry

/-- This wrapper keeps the evaluated line walk opaque at its concrete cap. -/
noncomputable def lineDecision {m n : Nat} (baseH : Hash) (ω : FullSecrets m n) (msg : Message) :
    Option (Nat × GoodDigest) × List Query :=
  (evalWithAnswerFn baseH (signSearch ω msg), queriedOn baseH (signSearch ω msg))

theorem lineDecision_before_open {sd sw p p₀} (h : Agrees sd sw p p₀)
    (baseH : Hash) (salts : Message → BitVec 256) (ws : WotsLeaf → Fin M_WOTS → BitVec 256) (msg : Message) :
    lineDecision baseH (secrets (m := M_FTS) p salts ws) msg =
    lineDecision baseH (secrets (m := M_FTS) p₀ salts ws) msg := sorry

attribute [local irreducible] lineDecision

theorem allowedAns_congr_disclosed {m n : Nat} {ω₁ ω₂ : FullSecrets m n} {st : DetState}
    (hc : SignedConsistent st.sd st.sw) (hw : ω₁.wotsRaw = ω₂.wotsRaw)
    (hv : vAgreeOn (DisclosedZ st.sd st.sw) ω₁.v ω₂.v)
    (hr : ∀ k, opened st.sd k → ω₁.record k = ω₂.record k) (q : Query) :
    allowedAnsZ ω₁ st q = allowedAnsZ ω₂ st q := sorry

private theorem search_zeroO {m n : Nat} (ω : FullSecrets m n) (msg : Message) (i : Nat) :
    prSearchZ ω msg 0 i = pure none := sorry

private theorem search_succO {m n : Nat} (ω : FullSecrets m n) (msg : Message) (fuel i : Nat) :
    prSearchZ ω msg (fuel + 1) i =
      (liftM (OracleSpec.query (spec := HashSpec) (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) :
        OracleComp HashSpec _) >>= fun ans =>
        match decodeHMsgTarget (l3CarryWith ω.v (topSpine ω.record)) ans with
        | none => prSearchZ ω msg fuel (i+1)
        | some gd => if (plantedSigZ ω msg i gd).isSome then pure (some (i, gd))
                     else prSearchZ ω msg fuel (i+1) := sorry

theorem prSearch_congr {mFts mWots : Nat} {base₁ base₂ : Hash}
    {ω₁ ω₂ : FullSecrets mFts mWots}
    (hH : ∀ r m, base₁ (wireHMsg r m) = base₂ (wireHMsg r m))
    (hpm : ω₁.prfMsg = ω₂.prfMsg) (hw : ω₁.wotsRaw = ω₂.wotsRaw)
    (hc : l3CarryWith ω₁.v (topSpine ω₁.record) = l3CarryWith ω₂.v (topSpine ω₂.record)) (msg : Message) :
    ∀ n i,
      evalWithAnswerFn base₁ (prSearchZ ω₁ msg n i) = evalWithAnswerFn base₂ (prSearchZ ω₂ msg n i) ∧
      queriedOn base₁ (prSearchZ ω₁ msg n i) = queriedOn base₂ (prSearchZ ω₂ msg n i) := sorry

private theorem lineDecision_base_congr {m n : Nat} {base₁ base₂ : Hash}
    (hH : ∀ r msg, base₁ (wireHMsg r msg) = base₂ (wireHMsg r msg))
    (ω : FullSecrets m n) (msg : Message) :
    lineDecision base₁ ω msg = lineDecision base₂ ω msg := sorry

private theorem disclosed_honestMsgChild_of_signed {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} (hcons : SignedConsistent sd sw)
    {w : WotsLeaf} (hw : (sw w).isSome) (b : Fin 2) :
    DisclosedZ sd sw (.inr (honestMsgChild w b)) := sorry

private theorem disclosed_auth0Site_of_signed {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} {w : WotsLeaf} (hw : (sw w).isSome) :
    DisclosedZ sd sw (.inr (auth0Site w)) := sorry

theorem canonicalParsedSig_congr_disclosed {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (gd : GoodDigest) (cws : Fin D_LAYERS → WotsDigits) (r : RVal) (ctrs : Fin D_LAYERS → Nat)
    (hgd : gd ∈ sd)
    (hsw : ∀ l : Fin D_LAYERS, sw (wotsLeafOfPos l (htPosToFin gd.htPos)) = some (ctrs l, cws l))
    {v₁ v₂ : CircuitVals} {f₁ f₂ : Records}
    (hv : vAgreeOn (DisclosedZ sd sw) v₁ v₂)
    (hr : ∀ k, opened sd k → f₁ k = f₂ k) :
    canonicalParsedSigZ v₁ f₁ gd cws r ctrs = canonicalParsedSigZ v₂ f₂ gd cws r ctrs := sorry

/-! ### 3. Splitting `H_msg` from `shared` (`detachedFinalPure`) -/

noncomputable def signStepDetPure (baseH : Hash) (ω : FullSecrets M_FTS M_WOTS)
    (st : DetState) (msg : Message) : Option CompactSig × DetState :=
  let d := lineDecision baseH ω msg
  signFromFound ω { st with honestH := d.2 ++ st.honestH } msg d.1

noncomputable def detachedQueryPure (baseH : Hash) (ω : FullSecrets M_FTS M_WOTS)
    (st : DetState) (q : Query) : OracleComp World (BitVec 256 × DetState) :=
  match allowedAnsZ ω st q with
  | some ans => pure (ans, st)
  | none =>
      if (hMsgFrame q).isSome then
        pure (baseH q, recordBadDet ω st q (baseH q))
      else do
        let y ← (liftM (World.query (.inr q)) : OracleComp World (BitVec 256))
        pure (y, recordBadDet ω st q y)

noncomputable def detachedRunHashPure {α : Type} (baseH : Hash) (ω : FullSecrets M_FTS M_WOTS) :
    OracleComp HashSpec α → DetState → OracleComp World (α × DetState) :=
  OracleComp.construct
    (fun a st => pure (a, st))
    (fun q _ recur st => detachedQueryPure baseH ω st q >>= fun p => recur p.1 p.2)

noncomputable def detachedInteractPure {α : Type} (baseH : Hash)
    (ω : FullSecrets M_FTS M_WOTS) :
    OracleComp (World + SigningSpec M167Sizes) α → Nat → Nat → DetState →
    OracleComp World (Option (α × Nat) × DetState) :=
  OracleComp.construct
    (fun a rem _ st => pure (some (a, rem), st))
    (fun q _ recur rem srem st =>
      match q with
      | .inl (.inl coin) =>
          (liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x => recur x rem srem st
      | .inl (.inr hq) =>
          if rem = 0 then pure (none, st)
          else detachedQueryPure baseH ω st hq >>= fun p => recur p.1 (rem - 1) srem p.2
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure (none, st)
          else
            let p := signStepDetPure baseH ω st msg
            recur p.1 (rem - 1) (srem - 1) p.2)

noncomputable def detachedFinalPureWin (baseH : Hash) (ω : FullSecrets M_FTS M_WOTS)
    (Q : Nat) (adv : Adversary M167Sizes) : OracleComp World DetState := do
  let pk := pkRootOf (ω.v.av topRootSite)
  let (res, st1) ← detachedInteractPure baseH ω (adv pk) Q (min Q LIFETIME) initDetState
  match res with
  | some (some forgery, remAfter) =>
      if st1.log.Contains forgery.message forgery.signature then pure st1
      else
        let (_, st2) ← detachedRunHashPure baseH ω
          (cut (fun _ => 1) (idealProgram .verify (forgery.message, pk, forgery.signature)) remAfter) st1
        pure st2
  | _ => pure st1

noncomputable def detachedFinalPure (baseH : Hash) (ω : FullSecrets M_FTS M_WOTS)
    (Q : Nat) (adv : Adversary M167Sizes) : OracleComp World DetState :=
  match (ω.record topKeyO).outcome with
  | .exhausted => pure initDetState
  | .found _ => detachedFinalPureWin baseH ω Q adv

theorem simulateQ_fixed_detachedQuery_eq_pure {base baseH : Hash}
    (hH : ∀ q, (hMsgFrame q).isSome → base q = baseH q)
    (ω : FullSecrets M_FTS M_WOTS) (st : DetState) (q : Query) :
    simulateQ (fixed base) (detachedQuery ω st q) =
      simulateQ (fixed base) (detachedQueryPure baseH ω st q) := sorry

theorem simulateQ_fixed_detachedRunHash_eq_pure {α : Type} {base baseH : Hash}
    (hH : ∀ q, (hMsgFrame q).isSome → base q = baseH q)
    (ω : FullSecrets M_FTS M_WOTS) (p : OracleComp HashSpec α) :
    ∀ st, simulateQ (fixed base) (detachedRunHash ω p st) =
      simulateQ (fixed base) (detachedRunHashPure baseH ω p st) := sorry

theorem simulateQ_fixed_detachedInteract_eq_pure {α : Type} {base baseH : Hash}
    (hH : ∀ q, (hMsgFrame q).isSome → base q = baseH q)
    (ω : FullSecrets M_FTS M_WOTS) (p : OracleComp (World + SigningSpec M167Sizes) α) :
    ∀ rem srem st, simulateQ (fixed base) (detachedInteract ω p rem srem st) =
      simulateQ (fixed base) (detachedInteractPure baseH ω p rem srem st) := sorry

theorem simulateQ_fixed_detachedFinal_eq_pure {base baseH : Hash}
    (hH : ∀ q, (hMsgFrame q).isSome → base q = baseH q)
    (ω : FullSecrets M_FTS M_WOTS) (Q : Nat) (adv : Adversary M167Sizes) :
    simulateQ (fixed base) (detachedFinal ω Q adv) =
      simulateQ (fixed base) (detachedFinalPure baseH ω Q adv) := sorry

private theorem footprint_detachedFinalPureWin_subset (baseH : Hash)
    (ω : FullSecrets M_FTS M_WOTS) (Q : Nat) (adv : Adversary M167Sizes) :
    footprint (detachedFinalPureWin baseH ω Q adv) ⊆
      (allDomain Q adv).filter (fun q => (hMsgFrame q).isNone) := sorry

theorem footprint_detachedFinalPure_subset (baseH : Hash) (ω : FullSecrets M_FTS M_WOTS)
    (Q : Nat) (adv : Adversary M167Sizes) : footprint (detachedFinalPure baseH ω Q adv) ⊆
      (allDomain Q adv).filter (fun q => (hMsgFrame q).isNone) := sorry

noncomputable def mergeHO (D : Finset Query)
    (gH : (D.filter (fun q => (hMsgFrame q).isSome)) → BitVec 256)
    (gO : (D.filter (fun q => (hMsgFrame q).isNone)) → BitVec 256) : Hash :=
  fun q =>
    if (hMsgFrame q).isSome then
      extend (D.filter (fun q => (hMsgFrame q).isSome)) ∅ gH q
    else
      extend (D.filter (fun q => (hMsgFrame q).isNone)) ∅ gO q

theorem mergeHO_of_not_isSome (D : Finset Query)
    (gH : (D.filter (fun q => (hMsgFrame q).isSome)) → BitVec 256)
    (gO : (D.filter (fun q => (hMsgFrame q).isNone)) → BitVec 256) {q : Query}
    (hq : ¬ (hMsgFrame q).isSome) :
    mergeHO D gH gO q = extend (D.filter (fun q => (hMsgFrame q).isNone)) ∅ gO q := sorry

theorem tableDraw_split_H (D : Finset Query) :
    𝒮[tableDraw D >>= fun g => pure (extend D ∅ g)] =
      𝒮[tableDraw (D.filter (fun q => (hMsgFrame q).isSome)) >>= fun gH =>
        tableDraw (D.filter (fun q => (hMsgFrame q).isNone)) >>= fun gO =>
        pure (mergeHO D gH gO)] := sorry

theorem detachedWinSt_eq_factor (Q : Nat) (adv : Adversary M167Sizes) :
    let D := allDomain Q adv
    let DH := D.filter (fun q => (hMsgFrame q).isSome)
    𝒮[detachedWinStZ Q adv] =
      𝒮[sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun prfMsg =>
        sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS) >>= fun wotsRaw =>
        tableDraw DH >>= fun gH =>
        initReveal D >>= fun v0 =>
        sampleRemZ D [] (fun _ => none) v0 >>= fun p =>
        (simulateQ shared (detachedFinalPure (extend DH ∅ gH) (secrets p prfMsg wotsRaw) Q adv)).run' ∅] := sorry

end
end ShrincsGolfCandidate.M167_2832.SecProjO2
