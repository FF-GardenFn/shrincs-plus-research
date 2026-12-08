import ShrincsGolfCandidate.M167_2832.SecPatch
import ShrincsGolfCandidate.M167_2832.SecPadRecord
import ShrincsGolfCandidate.M167_2832.SecPadTableProd

/-! Completion of the physical pad frames.  The index of a cache is a whole
tree; the index *in* a cache is the complete wire query, not the tweak. -/

namespace ShrincsGolfCandidate.M167_2832.SecOverlay

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open Wire Scheme SecCircuit SecFrame SecPatch
open ShrincsGolfCandidate.M167_2832.Budgets (tableDraw)
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] Scheme.padNonzeroM

noncomputable section

/-- Pointwise structural equations: reduce the decoded frame once, without
reducing construction of any heap or execution of the stopped search. -/
theorem structural_framed (base : Hash) (seed : BitVec 128) (v : CircuitVals) (f : ForestZ)
    {q : Query} {s : Site} {xs : List Node} (hf : frame q = some (s,xs)) :
    circuitOverlay base seed v f q =
      match padRole s with
      | some (.inl b) => (recordReplay (f b) q).getD (base q)
      | some (.inr b) => if selectedRootQuery (f b) = some q then v.av s else base q
      | none => if xs = (parents s).map (labelNode v) then v.av s else base q := sorry

theorem structural_unframed (base : Hash) (seed : BitVec 128) (v : CircuitVals) (f : ForestZ)
    {q : Query} (hf : frame q = none) :
    circuitOverlay base seed v f q =
      match prfFrame seed q with
      | some (s, some t) => combinePrfAns (v.sv s) (v.sv t)
      | some (s, none) => combinePrfAns (v.sv s) ((base q).extractLsb' 128 128)
      | none => base q := sorry

/-! The finite-product argument is independent of the number and shapes of
the trees. Disjointness is expressed by a partial *function* selecting the
owner of a query. Neither its addressed word nor a search length is fixed. -/

private def oneCell {I : Type} [DecidableEq I] {V : I → Type}
    (D : Finset Query) (owner : D → Option I)
    (read : (i : I) → V i → D → Option (BitVec 256))
    (i : I) (x : V i) (g : D → BitVec 256) (q : D) : BitVec 256 :=
  if owner q = some i then (read i x q).getD (g q) else g q

def cellsByOwner {I : Type} [DecidableEq I] {V : I → Type}
    (D : Finset Query) (owner : D → Option I)
    (read : (i : I) → V i → D → Option (BitVec 256))
    (L : List I) (f : (i : I) → V i) (g : D → BitVec 256) (q : D) : BitVec 256 :=
  match owner q with
  | some i => if i ∈ L then (read i (f i) q).getD (g q) else g q
  | none => g q

private theorem cellsByOwner_cons {I : Type} [DecidableEq I] {V : I → Type}
    (D : Finset Query) (owner : D → Option I)
    (read : (i : I) → V i → D → Option (BitVec 256))
    (i : I) (L : List I) (hi : i ∉ L) (x : V i) (f : (i : I) → V i) (g : D → BitVec 256) :
    cellsByOwner D owner read (i :: L) (Function.update f i x) g =
      oneCell D owner read i x (cellsByOwner D owner read L f g) := sorry

private theorem cellsByOwner_law {I α : Type} [DecidableEq I] {V : I → Type}
    (D : Finset Query) (owner : D → Option I)
    (read : (i : I) → V i → D → Option (BitVec 256))
    (m : (i : I) → ProbComp (V i)) (d : (i : I) → V i) (L : List I) (nd : L.Nodup)
    (localLaw : ∀ i ∈ L, ∀ k : (D → BitVec 256) → ProbComp α,
      𝒮[m i >>= fun x => tableDraw D >>= fun g => k (oneCell D owner read i x g)] =
      𝒮[tableDraw D >>= k])
    (k : (D → BitVec 256) → ProbComp α) :
    𝒮[PadTable.drawOnto m L d >>= fun f => tableDraw D >>= fun g =>
      k (cellsByOwner D owner read L f g)] = 𝒮[tableDraw D >>= k] := sorry

theorem bind_law_on_support {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β)
    (h : ∀ x ∈ support mx, 𝒮[f x] = 𝒮[g x]) :
    𝒮[mx >>= f] = 𝒮[mx >>= g] := sorry

/-- A coordinate in the product really came from its own kernel, including
when the output type depends on the coordinate. -/
theorem drawOnto_support_at {I : Type} [DecidableEq I] {V : I → Type}
    (m : (i : I) → ProbComp (V i)) (d : (i : I) → V i) (L : List I)
    {f : (i : I) → V i} (hf : f ∈ support (PadTable.drawOnto m L d))
    {i : I} (hi : i ∈ L) : f i ∈ support (m i) := sorry

/-- Each reachable, enabled physical key occurs once. In particular this
is not the range of a dense numbering of the lower positions. -/
def forestKeys : List TreeKey := by
  classical exact (Finset.univ.filter searched).toList

theorem mem_forestKeys (b : TreeKey) : b ∈ forestKeys ↔ searched b := sorry

theorem forestKeys_nodup : forestKeys.Nodup := sorry

attribute [local irreducible] forestKeys

/-- Never read at an enabled reachable coordinate: all such coordinates
are overwritten by drawOnto. The unused coordinates carry no stopped rows. -/
def emptyForest : ForestZ := fun _ =>
  ⟨⟨0, fun _ => 0, fun _ => 0⟩, [], .exhausted⟩

private abbrev initialRows (b : TreeKey) (v : CircuitVals) := initialTape v b
private noncomputable abbrev sampleRecord (b : TreeKey) := @SecCircuit.sampleRecord b

def recordKernel (v : CircuitVals) (b : TreeKey) : ProbComp (PadRecord b) :=
  sampleRecord b (padInputsOfVals b v) (initialRows b v)

def sampleForest (v : CircuitVals) : ProbComp ForestZ :=
  PadTable.drawOnto (recordKernel v) forestKeys emptyForest

open Classical in
/-- The conditional draw for one coordinate of sampleForest. -/
noncomputable def recordFromZ (k : TreeKey) (a : Site → BitVec 256) : ProbComp (PadRecord k) :=
  if searched k then recordKernel ⟨fun _ => 0, a⟩ k else pure (emptyForest k)

theorem sampled_record_valid (v : CircuitVals) {f : ForestZ} (hf : f ∈ support (sampleForest v)) :
    ValidForest v f := sorry

/-- Fixing ordinary values fixes the zero rows, not the outcome of any scan. -/
theorem sampleForest_marginal (v : CircuitVals) {b : TreeKey} (hb : searched b)
    (P : PadRecord b → Prop) :
    Pr[fun f => P (f b) | sampleForest v] = Pr[P | recordKernel v b] := sorry

theorem sampleForest_inert (v : CircuitVals) {b : TreeKey} (hb : ¬ searched b)
    {f : ForestZ} (hf : f ∈ support (sampleForest v)) : f b = emptyForest b := sorry

/-- The ordinary DAG handles the preloaded complete key at each searched
frame. Mask it out even if it was visited again at a positive tweak. -/
def extraOwner (v : CircuitVals) (q : Query) : Option TreeKey := by
  classical exact match frame q with
    | some (s,xs) => match padRole s with
      | some (.inl b) => if xs = (parents s).map (labelNode v) then none else some b
      | _ => none
    | none => none

def extraTable (D : Finset Query) (v : CircuitVals) (f : ForestZ) :=
  cellsByOwner D (fun q => extraOwner v q.val)
    (fun (b : TreeKey) (r : PadRecord b) (q : D) => recordReplay r q.val) forestKeys f

private theorem extraOwner_spec (v : CircuitVals) {b : TreeKey} {q : Query}
    (h : extraOwner v q = some b) :
    ∃ (s : Site) (xs : List Node), frame q = some (s,xs) ∧ padRole s = some (.inl b) ∧
      xs ≠ (parents s).map (labelNode v) := sorry

private theorem initial_extra_none (v : CircuitVals) {b : TreeKey} {q : Query}
    (h : extraOwner v q = some b) : initialReplay v b q = none := sorry

/-- All stopped dictionaries integrate out against one fresh finite table.
This is a fold of *adaptive-cache* completion laws, not a WOTS prefix fold. -/
theorem extraTable_law {α : Type} (D : Finset Query) (v : CircuitVals)
    (k : (D → BitVec 256) → ProbComp α) :
    𝒮[sampleForest v >>= fun f => tableDraw D >>= fun g => k (extraTable D v f g)] =
    𝒮[tableDraw D >>= k] := sorry

/-- Reserved root coordinates have no ordinary consumers. The top coordinate
is sampled even on an exhausted scan; in that case it programs no key. -/
def reserved (s : Site) : Bool :=
  match padRole s with | some (.inr _) => true | _ => false

def CircuitVals.withRoots (v : CircuitVals) (z : Site → BitVec 256) : CircuitVals :=
  ⟨v.sv, fun s => if reserved s then z s else v.av s⟩

private def fullHeight : Site → Bool
  | .htH l _ h _ => h.val + 1 == htHeight l.val
  | _ => false

private theorem below_not_reserved (s : Site) (h : fullHeight s = false) :
    reserved s = false := sorry

private theorem below_tree (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val))
    (h i : Nat) (hh : h < htHeight l.val) (hi : i < 2^(htHeight l.val - h)) :
    fullHeight (htTreeLabel l tr h i hh.le hi) = false := sorry

theorem baseline_withRoots (v : CircuitVals) (z : Site → BitVec 256) (b : TreeKey) :
    padInputsOfVals b (CircuitVals.withRoots v z) = padInputsOfVals b v ∧
      initialReplay (CircuitVals.withRoots v z) b = initialReplay v b := sorry

theorem parents_withRoots (v : CircuitVals) (z : Site → BitVec 256) (s : Site) :
    (parents s).map (labelNode (CircuitVals.withRoots v z)) = (parents s).map (labelNode v) := sorry

/-- The address for a root is chosen by the record, never by the word to be
installed there. A lower exhaustion chooses its ordinary pair; top exhaustion
has no address. -/
def rootAddress (f : ForestZ) (s : Site) : Option Query :=
  match padRole s with
  | some (.inr b) => selectedRootQuery (f b)
  | _ => none

def rootOwner (f : ForestZ) (q : Query) : Option Site :=
  match frame q with
  | some (s,_) => if rootAddress f s = some q then some s else none
  | none => none

private theorem rootOwner_address {f : ForestZ} {q : Query} {s : Site}
    (h : rootOwner f q = some s) : rootAddress f s = some q := sorry

def rootTable (D : Finset Query) (f : ForestZ) (roots : List Site) (z : Site → BitVec 256) :=
  cellsByOwner D (fun q => rootOwner f q.val) (fun _ a _ => some a) roots z

def rootDraw (roots : List Site) : ProbComp (Site → BitVec 256) :=
  PadTable.drawOnto (fun _ : Site => ($ᵗ BitVec 256 : ProbComp (BitVec 256))) roots (fun _ => 0)

theorem rootTable_law {α : Type} (D : Finset Query) (f : ForestZ) (roots : List Site)
    (nd : roots.Nodup) (k : (D → BitVec 256) → ProbComp α) :
    𝒮[rootDraw roots >>= fun z => tableDraw D >>= fun g => k (rootTable D f roots z g)] =
    𝒮[tableDraw D >>= k] := sorry

end
end ShrincsGolfCandidate.M167_2832.SecOverlay
