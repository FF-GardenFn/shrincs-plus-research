import ShrincsGolfCandidate.M167_2832.SecDetachedC
import ShrincsGolfCandidate.M167_2832.SiteMass
import ShrincsGolfCandidate.M167_2832.SecPadTableProd

/-! The lower-tree product component and its physical stopped-row law. -/

namespace ShrincsGolfCandidate.M167_2832.SecProjO2

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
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
open ShrincsGolfCandidate.M167_2832.SecDetached
open ShrincsGolfCandidate.M167_2832.MaxFormClosure (cNumM167 cDenM167 cMaxR cMax)
open ShrincsGolfCandidate.M167_2832.SiteMass
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel (fr fr_add fr_le_fr)
open scoped BigOperators ENNReal

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
set_option linter.constructorNameAsVariable false

attribute [local irreducible] M_WOTS sampleVec firstSome

/-! ### 1. `sampleFnOnto`: sampling independent draws onto a base function -/

def sampleFnOnto {α β : Type} [DecidableEq α] (L : List α) (f0 : α → β) (m : ProbComp β) :
    ProbComp (α → β) :=
  match L with
  | [] => pure f0
  | a :: rest => do
      let v ← m
      let f ← sampleFnOnto rest f0 m
      return Function.update f a v

@[simp] theorem sampleFnOnto_nil {α β : Type} [DecidableEq α] (f0 : α → β) (m : ProbComp β) :
    sampleFnOnto [] f0 m = pure f0 := sorry

@[simp] theorem probFailure_sampleFnOnto {α β : Type} [DecidableEq α] (L : List α) (f0 : α → β)
    (m : ProbComp β) (_hm : Pr[⊥ | m] = 0) :
    Pr[⊥ | sampleFnOnto L f0 m] = 0 := sorry

theorem sampleFnOnto_const_eq_sampleFn {α β : Type} [DecidableEq α] (L : List α) (dflt : β)
    (m : ProbComp β) :
    sampleFnOnto L (fun _ => dflt) m = sampleFn L dflt m := sorry

theorem sampleFnOnto_apply_not_mem {α β : Type} [DecidableEq α] (L : List α) (f0 : α → β)
    (m : ProbComp β) {a : α} (ha : a ∉ L) {f : α → β} (hf : f ∈ support (sampleFnOnto L f0 m)) :
    f a = f0 a := sorry

theorem sampleFnOnto_append {α β : Type} [DecidableEq α] (L1 L2 : List α) (f0 : α → β)
    (m : ProbComp β) :
    𝒮[sampleFnOnto (L1 ++ L2) f0 m] =
      𝒮[sampleFnOnto L2 f0 m >>= fun f1 => sampleFnOnto L1 f1 m] := sorry

theorem sampleFnOnto_perm {α β : Type} [DecidableEq α] {L1 L2 : List α} (hp : L1.Perm L2)
    (hnd : L1.Nodup) (f0 : α → β) (m : ProbComp β) :
    𝒮[sampleFnOnto L1 f0 m] = 𝒮[sampleFnOnto L2 f0 m] := sorry

theorem list_filter_split_perm {α : Type} (L : List α) (P Q : α → Bool)
    (hPQ : ∀ x, P x = true → Q x = true) :
    (L.filter (fun x => !P x)).Perm
      (L.filter (fun x => !Q x) ++ L.filter (fun x => Q x && !P x)) := sorry

theorem sampleFnOnto_split_filter {α β : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (P Q : α → Bool) (hPQ : ∀ x, P x = true → Q x = true) (f0 : α → β) (m : ProbComp β) :
    𝒮[sampleFnOnto (L.filter (fun x => !P x)) f0 m] =
      𝒮[sampleFnOnto (L.filter (fun x => Q x && !P x)) f0 m >>= fun f1 =>
        sampleFnOnto (L.filter (fun x => !Q x)) f1 m] := sorry

theorem sampleFnOnto_eval_one {α β : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (f0 : α → β) (m : ProbComp β) (hm : Pr[⊥ | m] = 0) {a : α} (ha : a ∈ L) :
    𝒮[sampleFnOnto L f0 m >>= fun f => pure (f a)] = 𝒮[m] := sorry

theorem sampleFnOnto_eval_two {α β : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (f0 : α → β) (m : ProbComp β) (hm : Pr[⊥ | m] = 0) {a b : α} (ha : a ∈ L) (hb : b ∈ L)
    (hab : a ≠ b) :
    𝒮[sampleFnOnto L f0 m >>= fun f => pure (f a, f b)] =
      𝒮[m >>= fun va => m >>= fun vb => pure (va, vb)] := sorry

/-! ### 2. `M167_2832` point-mass constants and arithmetic bounds against `cMax` -/

theorem cMax_eq_fr : cMax = fr cNumM167 cDenM167 := sorry

noncomputable def mS : ℝ≥0∞ := fr 1 (2 ^ 128)
noncomputable def m1 : ℝ≥0∞ := fr 1 (HI_1 * 2 ^ 121) + fr 1 (2 ^ 185)
noncomputable def mC : ℝ≥0∞ := fr 1 (HI_A * 2 ^ 121) + fr 1 (2 ^ 185)
noncomputable def mA : ℝ≥0∞ := fr 1 (HI_A * 2 ^ 120) + fr 1 (2 ^ 184)
noncomputable def mW : ℝ≥0∞ := fr K_HIT_144 (2 ^ 144)

theorem m1_le_mC : m1 ≤ mC := sorry

theorem mC_le_mA : mC ≤ mA := sorry

theorem mS_le_mA : mS ≤ mA := sorry

private theorem mA_le_inv2_127 : mA ≤ fr 1 (2 ^ 127) := sorry

private theorem mA_sq_le : mA * mA ≤ fr 1 (2 ^ 254) := sorry

theorem mC_add_mC_le_cMax : mC + mC ≤ cMax := sorry

theorem mS_add_m1_le_cMax : mS + m1 ≤ cMax := sorry

theorem mA_add_mA_sq_le_cMax : mA + mA * mA ≤ cMax := sorry

theorem mA_le_cMax : mA ≤ cMax := sorry
theorem mS_le_cMax : mS ≤ cMax := sorry

theorem mW_add_mA_sq_le_cMax : mW + mA * mA ≤ cMax := sorry

theorem mW_le_cMax : mW ≤ cMax := sorry

theorem probEvent_of_evalSPMF_eq {α : Type} {m₁ m₂ : ProbComp α} (h : 𝒮[m₁] = 𝒮[m₂]) (P : α → Prop) :
    Pr[P | m₁] = Pr[P | m₂] := sorry

theorem probEvent_comp_of_bind_eq {α β : Type} {m : ProbComp α} {m' : ProbComp β}
    {f : α → β} (h : 𝒮[m >>= fun x => pure (f x)] = 𝒮[m']) (Q : β → Prop) :
    Pr[fun x => Q (f x) | m] = Pr[Q | m'] := sorry


/-! The simulator stores a stopped prefix, never a completed column function.
The columns below appear only on the right of equalities of laws. -/

noncomputable section

abbrev Tweak := Fin PAD_TRIALS
abbrev drawNode := PadTable.nodeDraw merkleNodeOf

def tweakNode (t : Tweak) (z : Node) := z ^^^ BitVec.ofNat 129 t.val
def lowByte (x : Node) : Fin 256 := ⟨x.toNat % 256, Nat.mod_lt _ (by decide)⟩
def lowHit (x y : Node) : Bool := lowByte y == lowByte x

/-- Keep the numerator symbolic when reasoning about a bit of the tweak. -/
private theorem tweak_off (t : Tweak) {i : Nat} (hi : 120 ≤ i) :
    t.val.testBit i = false := sorry

private theorem red_low_bit (x : BitVec 256) {i : Nat} (hi : i < 120) :
    (merkleNodeOf x).getLsbD i = x.getLsbD i := sorry

private theorem red_xor (t : Tweak) (x : BitVec 256) :
    tweakNode t (merkleNodeOf x) = merkleNodeOf (x ^^^ BitVec.ofNat 256 t.val) := sorry

theorem merkle_xor_law (t : Fin 32768) :
    𝒮[drawNode >>= fun z => pure (z ^^^ BitVec.ofNat 129 t.val)] = 𝒮[drawNode] := sorry

def colLevel : Fin 4 → PadTable.Level 4 :=
  ![.here,.higher .here,.higher (.higher .here),.higher (.higher (.higher .here))]

theorem fixedTrial_pair_law (t : Fin 32768) (j : Fin 4) :
    𝒮[PadTable.worldDraw merkleNodeOf 4 >>= fun w =>
      pure (PadTable.coord (colLevel j) w.1.siblings,
        PadTable.operand merkleNodeOf (PadTable.before (colLevel j)) w.1.siblings w.2
          (tweakNode t w.1.pad))] =
    𝒮[drawNode >>= fun x => drawNode >>= fun y => pure (x,y)] := sorry

def remainingTweaks : List Tweak := (List.finRange (PAD_TRIALS-1)).map Fin.succ
def allTweaks : List Tweak := 0 :: remainingTweaks

theorem allTweaks_length : allTweaks.length = PAD_TRIALS := sorry

-- Only the length lemma and the zero/remaining decomposition are needed
-- below. Do not normalize the concrete nonzero list during unification.
attribute [local irreducible] remainingTweaks

abbrev Hist := PadTable.Record (PadTable.Attempt Tweak Node 4)
abbrev Raw11 := Fin 11 → BitVec 256

/-- Slots 0..3: fixed siblings; 4: left half; 5: pad D; 6: reserved full
root word; 7..10: exactly the four ordinary join words, bottom first. -/
def rawSlots : List (Fin 11) := [0,1,2,3,4,5,6,7,8,9,10]
theorem rawSlots_nodup : rawSlots.Nodup := sorry
theorem mem_rawSlots (i : Fin 11) : i ∈ rawSlots := sorry
def drawRaw11 := sampleFnOnto rawSlots (fun _ => 0#256) PadTable.wordDraw

def rawInputs (a : Raw11) : PadTable.Inputs Node 4 :=
  ⟨(merkleNodeOf (a 0),merkleNodeOf (a 1),merkleNodeOf (a 2),merkleNodeOf (a 3),()),
    merkleNodeOf (a 4), merkleNodeOf (a 5)⟩
def zeroTape (a : Raw11) : PadTable.Chain (BitVec 256) Unit 4 := (a 7,a 8,a 9,a 10,())

def recordKernel (a : Raw11) : ProbComp Hist :=
  let i := rawInputs a
  PadTable.afterZero merkleNodeOf i.siblings (fun t => tweakNode t i.pad) (lowHit i.left)
    (0 : Tweak) (PadTable.fromTape merkleNodeOf i.siblings (zeroTape a) (tweakNode 0 i.pad))
    remainingTweaks

/-- The two reads marked by zero have a shared raw word. Root raw is not read
by this kernel. Its selected input is installed by the overlay. -/
structure LowerBlock (b : TreeKeyZ) where
  raw : Raw11
  hist : Hist

def blockDraw (b : TreeKeyZ) : ProbComp (LowerBlock b) := do
  let a ← drawRaw11
  let r ← recordKernel a
  return ⟨a,r⟩

def LowerBlock.tableBlock {b : TreeKeyZ} (B : LowerBlock b) : PadTable.Block Tweak Node 4 :=
  (rawInputs B.raw, B.hist)

variable {α β : Type}

private theorem forget_root (i : PadTable.Inputs Node 4)
    (k : PadTable.Block Tweak Node 4 → ProbComp α) :
    𝒮[PadTable.wordDraw >>= fun _ =>
       PadTable.stackDraw PadTable.wordDraw 4 >>= fun v =>
       PadTable.afterZero merkleNodeOf i.siblings (fun t => tweakNode t i.pad) (lowHit i.left)
         (0 : Tweak) (PadTable.fromTape merkleNodeOf i.siblings v (tweakNode 0 i.pad)) remainingTweaks >>=
         fun r => k (i,r)] =
    𝒮[PadTable.scan merkleNodeOf i.siblings (fun t => tweakNode t i.pad) (lowHit i.left)
         pure allTweaks [] >>= fun r => k (i,r)] := sorry

/-- Only the small, ordinary address permutation is reduced here. Both the
record and its dependent continuation stay abstract. -/
private theorem raw_layout (k : PadTable.Inputs Node 4 →
      PadTable.Chain (BitVec 256) Unit 4 → ProbComp α) :
    𝒮[drawRaw11 >>= fun a => k (rawInputs a) (zeroTape a)] =
    𝒮[PadTable.boundaries merkleNodeOf 4 >>= fun i => PadTable.wordDraw >>= fun _ =>
      PadTable.stackDraw PadTable.wordDraw 4 >>= k i] := sorry

theorem block_table_law (b : TreeKeyZ) (k : PadTable.Block Tweak Node 4 → ProbComp α) :
    𝒮[blockDraw b >>= fun B => k B.tableBlock] =
    𝒮[PadTable.blockDraw merkleNodeOf 4 tweakNode lowHit allTweaks >>= k] := sorry

/-- The baseline case retains the completed function and the exact prefix
together. Its first four cells came from the ordinary circuit tape. -/
theorem stopped_completion_joint (a : Raw11) (k : Hist → PadTable.Cols Node 4 → ProbComp α) :
    let i := rawInputs a
    let start := fun t => tweakNode t i.pad
    let z := PadTable.fromTape merkleNodeOf i.siblings (zeroTape a) (start 0)
    𝒮[recordKernel a >>= fun r => PadTable.tables Node 4 >>= fun g =>
        k r (PadTable.fill (r.rev.map Prod.snd) g)] =
    𝒮[PadTable.tables Node 4 >>= fun g => let h := PadTable.fill [z] g
        k (PadTable.replayAfterZero merkleNodeOf i.siblings h start (lowHit i.left)
          (0 : Tweak) z remainingTweaks) h] := sorry

theorem block_raw_law (b : TreeKeyZ) (k : Raw11 → ProbComp α) :
    𝒮[blockDraw b >>= fun B => k B.raw] = 𝒮[drawRaw11 >>= k] := sorry

theorem lower_height (b : TreeKeyZ) : htHeight b.val.1.val = 10 := sorry
theorem lower_base (b : TreeKeyZ) : padBase b.val.1.val = 5 := sorry
theorem lower_joins (b : TreeKeyZ) : padJoins b.val.1.val = 4 := sorry

def blockHeight : Fin 11 → Nat := ![4,5,6,7,8,4,9,5,6,7,8]
def blockIndex : Fin 11 → Nat := ![30,14,6,2,0,31,0,15,7,3,1]
def blockAddress (b : TreeKeyZ) (i : Fin 11) : Site :=
  .htH b.val.1 b.val.2 ⟨blockHeight i, by rw [lower_height]; fin_cases i <;> decide⟩
    ⟨blockIndex i, sorry⟩

def tried (b : TreeKeyZ) (a : Tweak × PadTable.Path Node 4) (j : Fin 4) : TriedRow :=
  let row := PadTable.coord (colLevel j) a.2
  { trial := a.1.val, childHeight := 5 + j.val, parentIdx := 2^(4-j.val)-1,
    left := row.1.1, right := row.1.2, raw := row.2 }

/-- Recover the incoming operand at each cut, including the terminal result. -/
def pathField (p : PadTable.Path Node 4) (j : Fin 5) : Node :=
  if h : j.val < 4 then (PadTable.coord (colLevel ⟨j.val,h⟩) p).1.2
  else PadTable.lastWord p

def LowerBlock.toPadRecord {b : TreeKeyZ} (B : LowerBlock b) : PadRecord b.val :=
  let i := rawInputs B.raw
  let z := PadTable.fromTape merkleNodeOf i.siblings (zeroTape B.raw) i.pad
  let vals (p : PadTable.Path Node 4) (j : Fin (padJoins b.val.1.val + 1)) :=
    pathField p ⟨j.val, sorry⟩
  { inputs := ⟨i.left,vals z,fun j =>
       PadTable.coord (colLevel ⟨j.val, sorry⟩) i.siblings⟩
    rows := B.hist.rev.reverse.flatMap fun a => (List.finRange 4).map (tried b a)
    outcome := match B.hist.winner with
      | some (t,p) => .found ⟨t.val,vals p⟩
      | none => .exhausted }

def selectedOrZero {k : TreeKey} (r : PadRecord k) : Node × Node :=
  (r.inputs.left, match r.outcome with
    | .found w => w.path (Fin.last _)
    | .exhausted => r.inputs.basePath (Fin.last _))
def LowerBlock.selectedOrZeroPair {b : TreeKeyZ} (B : LowerBlock b) := selectedOrZero B.toPadRecord

/-- Fixed ordinary tape: the stopped dictionary and its completion, with
the record serialized to the SPEC fields. No row of the completion is visible. -/
theorem stopped_record_joint (b : TreeKeyZ) (a : Raw11)
    (k : PadRecord b.val → PadTable.Cols Node 4 → ProbComp α) :
    let i := rawInputs a
    let start := fun t => tweakNode t i.pad
    let z := PadTable.fromTape merkleNodeOf i.siblings (zeroTape a) (start 0)
    𝒮[recordKernel a >>= fun r => PadTable.tables Node 4 >>= fun g =>
      k (LowerBlock.toPadRecord (b := b) ⟨a,r⟩) (PadTable.fill (r.rev.map Prod.snd) g)] =
    𝒮[PadTable.tables Node 4 >>= fun g => let h := PadTable.fill [z] g
      k (LowerBlock.toPadRecord (b := b) ⟨a,PadTable.replayAfterZero merkleNodeOf i.siblings h start
        (lowHit i.left) (0 : Tweak) z remainingTweaks⟩) h] := sorry

theorem block_record_law (b : TreeKeyZ) (k : Raw11 → PadRecord b.val → ProbComp α) :
    𝒮[blockDraw b >>= fun B => k B.raw B.toPadRecord] =
    𝒮[drawRaw11 >>= fun a => PadTable.tables Node 4 >>= fun g =>
      let i := rawInputs a
      let start := fun t => tweakNode t i.pad
      let z := PadTable.fromTape merkleNodeOf i.siblings (zeroTape a) (start 0)
      let h := PadTable.fill [z] g
      k a (LowerBlock.toPadRecord (b := b) ⟨a,PadTable.replayAfterZero merkleNodeOf i.siblings h start
        (lowHit i.left) (0 : Tweak) z remainingTweaks⟩)] := sorry

private theorem node_atom (z : Node) : Pr[= z | drawNode] ≤ mA := sorry

private theorem replay_input {b : TreeKeyZ} (B : LowerBlock b) (j : Fin 4) (s z : Node)
    (hit : (recordReplay B.toPadRecord (joinZ b.val (Fin.cast (lower_joins b).symm j) s z)).isSome = true) :
    PadTable.containsKey (colLevel j) (s,z) B.tableBlock := sorry

theorem stoppedKey_le (b : TreeKeyZ) (j : Fin 4) (s z : Node) :
    Pr[fun B => (recordReplay B.toPadRecord (joinZ b.val (Fin.cast (lower_joins b).symm j) s z)).isSome = true | blockDraw b] ≤
      (32768 : ℝ≥0∞) * mA * mA := sorry

private theorem scan_keeps_head {c : Nat} (s : PadTable.Sibs Node c) (start : Tweak → Node)
    (hit : Node → Bool) (ts : List Tweak) (old : List (PadTable.Attempt Tweak Node c))
    (first : PadTable.Attempt Tweak Node c) (hfirst : old.reverse.head? = some first)
    {r} (hr : r ∈ support (PadTable.scan merkleNodeOf s start hit pure ts old)) :
    r.rev.reverse.head? = some first := sorry

private theorem kernel_head (a : Raw11) {r} (h : r ∈ support (recordKernel a)) :
    let i := rawInputs a
    r.rev.reverse.head? = some (0,PadTable.fromTape merkleNodeOf i.siblings
      (zeroTape a) i.pad) := sorry

theorem selectedPair_of_support {b : TreeKeyZ} {B : LowerBlock b} (h : B ∈ support (blockDraw b)) :
    PadTable.selectedPair B.tableBlock = some B.selectedOrZeroPair := sorry

theorem merkle_byte_uniform (b : Fin 256) : Pr[fun x => lowByte x = b | drawNode] = fr 1 256 := sorry

/-! At the last column the ordered keys have already been fixed. The following
induction works on this list, not on the concrete bound. A second occurrence
of a failed key tests exactly the word seen at its first occurrence. -/
namespace Terminal
open Classical
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel (fr_eq_coe fr_ne_top)

abbrev Key := Node × Node
abbrev Report := Bool × (Node × Node)
abbrev Atom (y : Node) := Pr[= y | drawNode]

def first (x : Node) : List Node → Option Node
  | [] => none
  | y::ys => if lowHit x y then some y else first x ys

def fresh (seen : Finset Key) : List Key → List Key
  | [] => []
  | q::qs => if q ∈ seen then fresh seen qs else q :: fresh (insert q seen) qs

private theorem fresh_outside (seen : Finset Key) (qs : List Key) :
    ∀ q ∈ fresh seen qs, q ∉ seen := sorry

private theorem fresh_nodup (seen : Finset Key) (qs : List Key) : (fresh seen qs).Nodup := sorry

private theorem first_fresh (get : Key → Node) (x : Node) (qs : List Key)
    (seen : Finset Key) (miss : ∀ q ∈ seen, lowHit x (get q) ≠ true) :
    first x (qs.map get) = first x ((fresh seen qs).map get) := sorry

def words : Nat → ProbComp (List Node)
  | 0 => pure []
  | n+1 => do let z ← drawNode; let zs ← words n; return z::zs

private theorem column_refresh (q : Key) (k : PadTable.Column Node → ProbComp α) :
    𝒮[PadTable.wordDraw >>= fun v => PadTable.columnDraw Node >>= fun g => k (Function.update g q v)] =
    𝒮[PadTable.columnDraw Node >>= k] := sorry

private theorem column_words (qs : List Key) (hn : qs.Nodup) (k : List Node → ProbComp α) :
    𝒮[PadTable.columnDraw Node >>= fun g => k (qs.map fun q => merkleNodeOf (g q))] =
    𝒮[words qs.length >>= k] := sorry

def pick (x : Node) : Nat → ProbComp (Option Node)
  | 0 => pure none
  | n+1 => do let y ← drawNode; if lowHit x y then pure (some y) else pick x n

private theorem first_words (x : Node) (n : Nat) (k : Option Node → ProbComp α) :
    𝒮[words n >>= fun ys => k (first x ys)] = 𝒮[pick x n >>= k] := sorry

def observe (x zero : Node) (o : Option Node) : Report := (o.isSome,x,o.getD zero)
def atLeft (x : Node) (n : Nat) : ProbComp Report := do
  let y ← drawNode
  if lowHit x y then return observe x y (some y)
  else do let o ← pick x n; return observe x y o

def inspect (q : Key) (qs : List Key) : ProbComp Report := do
  let x ← drawNode
  let g ← PadTable.columnDraw Node
  let read := fun k => merkleNodeOf (g k)
  return observe x (read q) (first x ((q::qs).map read))

private theorem inspect_law (q : Key) (qs : List Key) :
    𝒮[inspect q qs] = 𝒮[drawNode >>= fun x => atLeft x (fresh {q} qs).length] := sorry

private theorem no_event (m : ProbComp α) : Pr[fun _ : α => False | m] = 0 := sorry
attribute [local simp] no_event

private abbrev hitRate := fr 1 256
private abbrev missRate := fr 255 256

private theorem hit_mass (x : Node) : Pr[fun y => lowHit x y = true | drawNode] = hitRate := sorry

private theorem miss_mass (x : Node) : Pr[fun y => ¬ lowHit x y = true | drawNode] = missRate := sorry

private theorem hit_scale : hitRate * 256 = 1 := sorry
private theorem miss_scale : missRate * fr 256 255 = 1 := sorry

/-- The outcome mass depends on the count of distinct keys alone. -/
def mass (f : Bool) : Nat → ℝ≥0∞
  | 0 => if f then 0 else 1
  | n+1 => (if f then hitRate else 0) + missRate * mass f n

private theorem pick_step (x : Node) (n : Nat) (P : Option Node → Prop) :
    Pr[P | pick x (n+1)] =
      Pr[fun y => lowHit x y = true ∧ P (some y) | drawNode] +
        missRate * Pr[P | pick x n] := sorry

private theorem phase_pick (x : Node) (f : Bool) (n : Nat) :
    Pr[fun o => o.isSome = f | pick x n] = mass f n := sorry

private theorem point_pick (x z : Node) (n : Nat) :
    Pr[fun o => o = some z | pick x n] =
      mass true n * (if lowHit x z then 256 * Atom z else 0) := sorry

private theorem map_event (m : ProbComp α) (g : α → β) (P : β → Prop) :
    Pr[P | m >>= fun x => pure (g x)] = Pr[fun x => P (g x) | m] := sorry

private theorem at_phase (x : Node) (n : Nat) (f : Bool) :
    Pr[fun a => a.1 = f | atLeft x n] = mass f (n+1) := sorry

private theorem at_success (x : Node) (n : Nat) (z : Node) :
    Pr[fun a => a.1 = true ∧ a.2.2 = z | atLeft x n] =
      mass true (n+1) * (if lowHit x z then 256 * Atom z else 0) := sorry

private theorem at_exhaust (x : Node) (n : Nat) (z : Node) :
    Pr[fun a => a.1 = false ∧ a.2.2 = z | atLeft x n] =
      mass false (n+1) * (if lowHit x z then 0 else fr 256 255 * Atom z) := sorry

def weight (s z : Node) (f : Bool) : ℝ≥0∞ :=
  if f then (if lowByte s = lowByte z then 256 else 0)
  else (if lowByte s = lowByte z then 0 else fr 256 255)

private theorem at_point (x z : Node) (n : Nat) (f : Bool) :
    Pr[fun a => a.1 = f ∧ a.2.2 = z | atLeft x n] =
      mass f (n+1) * (weight x z f * Atom z) := sorry

private theorem at_left_support (x : Node) (n : Nat) {a : Report} (ha : a ∈ support (atLeft x n)) :
    a.2.1 = x := sorry

theorem inspect_fiber (q : Key) (qs : List Key) (s z : Node) (f : Bool) :
    Pr[fun a => a.1 = f ∧ a.2 = (s,z) | inspect q qs] =
      Pr[fun a => a.1 = f | inspect q qs] * (weight s z f * Atom s * Atom z) := sorry

/-- The first three columns determine the complete key in the fourth column.
This function has neither the independent left half nor the last table as an
argument. Repeated *complete* keys are handled by `first_fresh`. -/
def key (s : PadTable.Sibs Node 4) (d : Node) (g₀ g₁ g₂ : PadTable.Column Node) (t : Tweak) : Key :=
  let u₁ := merkleNodeOf (g₀ (s.1,tweakNode t d))
  let u₂ := merkleNodeOf (g₁ (s.2.1,u₁))
  let u₃ := merkleNodeOf (g₂ (s.2.2.1,u₂))
  (s.2.2.2.1,u₃)

def «prefix» (ts : List Tweak) : ProbComp (Key × List Key) := do
  let s ← PadTable.stackDraw drawNode 4
  let d ← drawNode
  let g₀ ← PadTable.columnDraw Node
  let g₁ ← PadTable.columnDraw Node
  let g₂ ← PadTable.columnDraw Node
  let k := key s d g₀ g₁ g₂
  return (k 0,ts.map k)

def summary (B : PadTable.Block Tweak Node 4) : Report :=
  (B.2.winner.isSome,(PadTable.selectedPair B).getD (0,0))

private theorem mapped_first (out : α → Node) (x : Node) (ts old : List α) :
    (PadTable.stopAtHit (fun a => lowHit x (out a)) ts old).winner.map out =
      first x (ts.map out) := sorry

private theorem recorded_observe (s : PadTable.Sibs Node 4) (x d : Node)
    (g₀ g₁ g₂ g₃ : PadTable.Column Node) (ts : List Tweak) :
    let i : PadTable.Inputs Node 4 := ⟨s,x,d⟩
    let gs : PadTable.Cols Node 4 := (g₀,g₁,g₂,g₃,())
    let k := key s d g₀ g₁ g₂
    let read := fun q => merkleNodeOf (g₃ q)
    summary (PadTable.recorded merkleNodeOf tweakNode lowHit (0::ts) (i,gs)) =
      observe x (read (k 0)) (first x (((0::ts).map k).map read)) := sorry

private theorem four_cols (k : PadTable.Cols Node 4 → ProbComp α) :
    (PadTable.tables Node 4 >>= k) =
    (PadTable.columnDraw Node >>= fun g₀ => PadTable.columnDraw Node >>= fun g₁ =>
     PadTable.columnDraw Node >>= fun g₂ => PadTable.columnDraw Node >>= fun g₃ =>
     k (g₀,g₁,g₂,g₃,())) := sorry

private theorem prefix_law (ts : List Tweak) :
    𝒮[PadTable.blockDraw merkleNodeOf 4 tweakNode lowHit (0::ts) >>= fun B => pure (summary B)] =
    𝒮[«prefix» ts >>= fun p => inspect p.1 p.2] := sorry

theorem physical_event (b : TreeKeyZ) (P : Report → Prop) :
    Pr[fun B => P (B.hist.winner.isSome,B.selectedOrZeroPair) | blockDraw b] =
      Pr[P | «prefix» remainingTweaks >>= fun p => inspect p.1 p.2] := sorry

end Terminal

/-- Joint, unnormalized fibers. The number of distinct terminal keys is
allowed to depend on all the preceding columns. -/
theorem terminal_distinct_fiber (b : TreeKeyZ) (s z : Node) (found : Bool) :
    let p := blockDraw b
    let phase := fun B : LowerBlock b => B.hist.winner.isSome = found
    let weight := if found then
        (if lowByte s = lowByte z then (256 : ℝ≥0∞) else 0)
      else (if lowByte s = lowByte z then 0 else fr 256 255)
    Pr[fun B => phase B ∧ B.selectedOrZeroPair = (s,z) | p] =
      Pr[phase | p] * (weight * Pr[= s | drawNode] * Pr[= z | drawNode]) := sorry

theorem unsignedPair_le (b : TreeKeyZ) (s z : Node) :
    Pr[fun B => B.selectedOrZeroPair = (s,z) | blockDraw b] ≤ 256 * mA * mA := sorry

/-- Independent fallback from the union over all tweaks. This also includes
the zero pair on exhaustion; it does not add another term for that branch. -/
theorem unsignedPair_trials_le (b : TreeKeyZ) (s z : Node) :
    Pr[fun B => B.selectedOrZeroPair = (s,z) | blockDraw b] ≤ (32768 : ℝ≥0∞)*mA*mA := sorry

theorem pad_site_charges :
    mA + 32768*mA*mA ≤ cMax ∧ mW + 32768*mA*mA ≤ cMax := sorry

theorem selected_site_charges :
    mA + 256*mA*mA ≤ cMax ∧ mW + 256*mA*mA ≤ cMax := sorry

end
end ShrincsGolfCandidate.M167_2832.SecProjO2
