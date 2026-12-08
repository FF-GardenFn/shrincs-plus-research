import ShrincsGolfCandidate.M167_2832.SecFrame
import ShrincsGolfCandidate.M167_2832.BudgetsCompleteness
import ShrincsGolfCandidate.M167_2832.BudgetsPad
import ShrincsGolfCandidate.M167_2832.SchemePadFacts
import ShrincsGolfCandidate.M167_2832.SiteMass

/-! Price a scan after its ordinary zero rows, and a single structural-key
event before any interaction. The cache may contain arbitrary other frames. -/
namespace ShrincsGolfCandidate.M167_2832.SecPadFailure

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open Scheme Wire Budgets SiteMass SecCircuit SecFrame SecCircuit.PadRows
open ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1500000
namespace ColumnRun
open PadTable

abbrev Addr (d : Nat) := Level d → Node × Node → Query

def Separate {d : Nat} (f : Addr d) :=
  ∀ e e' u u', f e u = f e' u' → e = e' ∧ u = u'

def tail {n : Nat} (f : Addr (n+1)) : Addr n := fun e => f (.higher e)

theorem separate_tail {n : Nat} {f : Addr (n+1)} (hf : Separate f) : Separate (tail f) := sorry

def actual (k : TreeKey) : Addr (Depth k) := fun e uv => joinZ k (offset e) uv.1 uv.2

theorem actual_separate (k : TreeKey) : Separate (actual k) := sorry

/-- Restriction of a real cache to the complete keys in these columns.
Only the fixed left sibling at each column matters. -/
def Models {d : Nat} (f : Addr d) (s : Sibs Node d) (c : RCache) (old : List (Path Node d)) : Prop :=
  ∀ (e : Level d) z, c (f e (coord e s,z)) = lookup (coord e s,z) (old.map (coord e))

def put : {d : Nat} → Addr d → Path Node d → RCache → RCache
  | 0, _, _, c => c
  | _+1, f, p, c => put (tail f) p.2 (c.cacheQuery (f .here p.1.1) p.1.2)

theorem put_off {d : Nat} (f : Addr d) (p : Path Node d) (c : RCache) {q : Query}
    (off : ∀ e uv, q ≠ f e uv) : put f p c q = c q := sorry

theorem put_cell {d : Nat} (f : Addr d) (hf : Separate f) (p : Path Node d) (c : RCache)
    (e : Level d) (uv : Node × Node) :
    put f p c (f e uv) = if uv = (coord e p).1 then some (coord e p).2 else c (f e uv) := sorry

theorem models_put {d : Nat} {f : Addr d} {s : Sibs Node d} {c : RCache} {old : List (Path Node d)}
    (hf : Separate f) (hm : Models f s c old) (p : Path Node d) : Models f s (put f p c) (p::old) := sorry

def pathM : {d : Nat} → Addr d → Sibs Node d → Node → OracleComp HashSpec (Path Node d)
  | 0, _, _, u => pure u
  | _+1, f, s, u => do
    let v ← hQuery (f .here (s.1,u))
    let p ← pathM (tail f) s.2 (merkleNodeOf v)
    pure (((s.1,u),v),p)

theorem eval_pathM {d : Nat} (f : Addr d) (s : Sibs Node d) (h : Hash) (u : Node) :
    evalWithAnswerFn h (pathM f s u) = path merkleNodeOf s (tabulate d (fun e uv => h (f e uv))) u := sorry

private theorem already (c : RCache) (q : Query) {u : Raw} (hu : c q = some u) :
    c.cacheQuery q u = c := sorry

/-- Equality of programs with their resulting cache, not just equality of
marginal hit probabilities. Repeated operands keep the *old* raw answer. -/
theorem ro_path {d : Nat} (f : Addr d) (hf : Separate f) (s : Sibs Node d)
    (u : Node) (c : RCache) (old : List (Path Node d)) (hm : Models f s c old) :
    roRun (pathM f s u) c =
      drawPath merkleNodeOf s old u >>= fun p => pure (p,put f p c) := sorry

def historyM (k : TreeKey) (i : PadInputs k.1.val) :
    List Nat → List (AttemptK k) → OracleComp HashSpec (History k)
  | [], old => pure ⟨old,none⟩
  | t::ts, old => do
    let p ← pathM (actual k) (sibs (k := k) i) (start i t)
    if hit i (lastWord p) then pure ⟨(t,p)::old,some (t,p)⟩
    else historyM k i ts ((t,p)::old)

theorem eval_historyM (k : TreeKey) (i : PadInputs k.1.val) (h : Hash)
    (ts : List Nat) (old : List (AttemptK k)) :
    evalWithAnswerFn h (historyM k i ts old) =
      replay merkleNodeOf (sibs (k := k) i) (columns k h) (start i) (hit i) ts old := sorry

theorem ro_history (k : TreeKey) (i : PadInputs k.1.val) (ts : List Nat)
    (old : List (AttemptK k)) (c : RCache) (hm : Models (actual k) (sibs (k := k) i) c (old.map Prod.snd)) :
    (Prod.fst <$> roRun (historyM k i ts old) c) =
      scan merkleNodeOf (sibs (k := k) i) (start i) (hit i) pure ts old := sorry

end ColumnRun

private theorem run_fst_law {A : Type} (p q : OracleComp HashSpec A) (c : RCache)
    (he : ∀ h, evalWithAnswerFn h p = evalWithAnswerFn h q) :
    𝒮[Prod.fst <$> roRun p c] = 𝒮[Prod.fst <$> roRun q c] := sorry

private theorem scan_event (k : TreeKey) (i : PadInputs k.1.val) (n t : Nat) (old : List (AttemptK k))
    (c : RCache) (hm : ColumnRun.Models (ColumnRun.actual k) (sibs (k := k) i) c (old.map Prod.snd)) :
    Pr[fun z => z.1 = .exhausted | roRun (scanM (k := k) i n t) c] =
      Pr[fun a => a.winner = none |
        PadTable.scan merkleNodeOf (sibs (k := k) i) (start i) (hit i) pure (counters n t) old] := sorry

def padPointMass : ℝ≥0∞ := fr 1 MERKLE_RADIX + fr 1 (2^184)
def residueFloor (m : Nat) : ℝ≥0∞ := fr (2^120 / m) (2^120)

theorem atom_le (x : Node) : Pr[= x | PadTable.nodeDraw merkleNodeOf] ≤ padPointMass := sorry

/-- For each high part and each *complete* block of m consecutive low
words, choose the unique low word with the requested residue. There need
not be a complete block at the end; the top modulus does not divide 2^120. -/
theorem residue_floor (m : Nat) (hm : 0 < m) (r : Nat) (hr : r < m) :
    residueFloor m ≤ Pr[fun v : Node => v.toNat % m = r | PadTable.nodeDraw merkleNodeOf] := sorry

private theorem base_le (l : Nat) (i : PadInputs l) :
    residueFloor (padMod l) ≤ Pr[fun v => hit i v = true | PadTable.nodeDraw merkleNodeOf] := sorry

private theorem small_atom : ((PAD_TRIALS+1 : Nat) : ℝ≥0∞)*padPointMass ≤ 1 := sorry

private theorem rate_eq (d m : Nat) (hd : 0 < d) (hd' : d ≤ 4) :
    PadTable.hitRate (d-1) PAD_TRIALS padPointMass (residueFloor m) = ENNReal.ofReal (padHit d m) := sorry


theorem start_injective {l : Nat} (i : PadInputs l) {t u : Nat} (ht : t < PAD_TRIALS)
    (hu : u < PAD_TRIALS) (he : start i t = start i u) : t = u := sorry

private theorem distinct_starts {l : Nat} (i : PadInputs l) (n t : Nat) (hb : t+n ≤ PAD_TRIALS) :
    ((counters n t).map (start i)).Nodup := sorry

def bottomRights : {d : Nat} → List (PadTable.Path Node d) → List Node
  | 0, _ => []
  | _+1, old => PadTable.rights old

/-- Separate physical frames; the cache may contain arbitrary other queries.
Repeated keys cost no new word. A previous attempt contributes at most one
right operand to each column. -/
structure CleanZ {k : TreeKey} (i : PadInputs k.1.val) (t : Nat) (seen : List (AttemptK k))
    (c : RCache) : Prop where
  cache : ColumnRun.Models (ColumnRun.actual k) (sibs (k := k) i) c (seen.map Prod.snd)
  count : seen.length ≤ t
  fresh : ∀ u, t ≤ u → u < PAD_TRIALS → start i u ∉ bottomRights (seen.map Prod.snd)

private theorem depth_bounds (k : TreeKey) : 0 < Depth k ∧ Depth k ≤ 4 := sorry

private theorem abstract_tail (d : Nat) (hd : 0 < d) (s : PadTable.Sibs Node d)
    (start' : Nat → Node) (test : Node → Bool) (ts : List Nat) (seen : List (PadTable.Attempt Nat Node d))
    (m : Nat) (base : residueFloor m ≤ Pr[fun v => test v = true | PadTable.nodeDraw merkleNodeOf])
    (cap : seen.length + ts.length ≤ PAD_TRIALS) (distinct : (ts.map start').Nodup)
    (fresh : ∀ u ∈ ts, start' u ∉ bottomRights (seen.map Prod.snd)) :
    Pr[fun a => a.winner = none | PadTable.scan merkleNodeOf s start' test pure ts seen] ≤
      (1 - PadTable.hitRate (d-1) PAD_TRIALS padPointMass (residueFloor m))^ts.length := sorry

theorem searchLoss_leZ {k : TreeKey} (i : PadInputs k.1.val) (n t : Nat) (seen : List (AttemptK k))
    (c : RCache) (clean : CleanZ (k := k) i t seen c) (bound : t+n ≤ PAD_TRIALS) :
    Pr[fun z => z.1 = .exhausted | roRun (nonzeroScan (k := k) i n t) c] ≤
      (1-ENNReal.ofReal (padHit (Depth k) (padMod k.1.val)))^n := sorry

private def CacheComplete (c : RCache) (h : Hash) : Prop := ∀ q a, c q = some a → h q = a

/-- The pilot's completes_run/new_cell_queried, with the converse domain
invariant. A query already present before this call stays present. -/
private theorem cache_trace {A : Type} (p : OracleComp HashSpec A) :
    ∀ (c : RCache) (x : A × RCache) (h : Hash), x ∈ support (roRun p c) → CacheComplete x.2 h →
    CacheComplete c h ∧ evalWithAnswerFn h p = x.1 ∧
      ∀ q, x.2 q ≠ none ↔ c q ≠ none ∨ q ∈ queryTrace h p := sorry

private def withTip {A Z : Type} : (d : Nat) → (PadTable.Level d → A) → Z → PadTable.Chain A Z d
  | 0, _, z => z
  | n+1, f, z => (f .here, withTip n (fun j => f (.higher j)) z)

private theorem coord_withTip {A Z : Type} {d : Nat} (f : PadTable.Level d → A) (z : Z)
    (e : PadTable.Level d) : PadTable.coord e (withTip d f z) = f e := sorry

private def prior (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) : PadTable.Path Node (Depth k) :=
  withTip _ (fun e => let j := offset e
    let x := i.sibling j
    let y := i.basePath j.castSucc
    ((x,y),h (joinZ k j x y))) (i.basePath (Fin.last _))

private theorem bottom_singleton {d : Nat} (hd : 0 < d) (p : PadTable.Path Node d) :
    bottomRights [p] = [(PadTable.coord (level ⟨0,hd⟩) p).1.2] := sorry

/-- At a fixed physical lower tree use the ordinary traversal for live leaf
zero, with its true sibling. The capture and the spine do not depend on
which live authentication path requested this build. At the top use the
ordinary level-by-level heap, exactly as in buildL3HeapM. -/
def ordinaryPadInputsM (seed : BitVec 128) (l tr : Nat) : OracleComp HashSpec (PadInputs l) :=
  if l = 3 then (fun hp : L3Heap => PadInputs.ofNodes l (fun h j => (hp.level h).getD j 0)) <$>
      ordinaryL3HeapM seed
  else do
    let (a,_) ← htLeafM seed l tr 1 none
    let depth := htHeight l - 1
    let walk := htSubtreeCapM seed l tr 0 (fun _ => 0) 1 (merkleNodeOf a) depth
    let (_,xs) ← walk 0
    let (_,ys) ← walk (2^depth)
    pure (PadInputs.ofNodes l (fun h j => ((xs++ys).lookup (h,j)).getD 0))

/-- Macro for the SC structural test. Its first stage is the ordinary build
at this physical tree (not a collection of independent baseline answers). -/
abbrev padTest (seed : BitVec 128) (l tr : Nat) : OracleComp HashSpec (PadResult (PadSpine l)) :=
  ordinaryPadInputsM seed l tr >>= searchPadM l tr

private theorem ordinary_clean (seed : BitVec 128) (k : TreeKey) (hk : searched k)
    {x : PadInputs k.1.val × RCache} (hx : x ∈ support (roRun (ordinaryPadInputsM seed k.1.val k.2.val) ∅)) :
    ∃ seen, CleanZ (k := k) x.1 1 seen x.2 := sorry

private theorem bind_support_bound {A B : Type} (m : ProbComp A) (f : A → ProbComp B)
    (P : B → Prop) (b : ℝ≥0∞) (hb : ∀ x ∈ support m, Pr[P | f x] ≤ b) :
    Pr[P | m >>= f] ≤ b := sorry

theorem physical_exhaustion_leZ (seed : BitVec 128) (k : TreeKey) (hk : searched k) :
    Pr[fun r => r = .exhausted | withRandomOracle (padTest seed k.1.val k.2.val)] ≤
      (1-ENNReal.ofReal (padHit (Depth k) (padMod k.1.val)))^(PAD_TRIALS-1) := sorry

theorem top_exhaustion_leZ (seed : BitVec 128) :
    Pr[fun r => r = .exhausted | withRandomOracle (padTest seed 3 0)] ≤ (1/2 : ℝ≥0∞)^294 := sorry

theorem lower_exhaustion_leZ (seed : BitVec 128) (b : TreeKeyZ) :
    Pr[fun r => r = .exhausted | withRandomOracle (padTest seed b.val.1.val b.val.2.val)] ≤
      (1-ENNReal.ofReal (padHit 4 256))^(PAD_TRIALS-1) := sorry

/-- Transfer a fixed physical test to any finite table covering its footprint. -/
theorem test_marginal {A : Type} (p : OracleComp HashSpec A) (P : A → Prop) (D : Finset Query)
    (cover : footprint p ⊆ D) :
    Pr[P | withRandomOracle p] = Pr[fun g => P (evalWithAnswerFn (extend D ∅ g) p) | tableDraw D] := sorry

private def failed {A : Type} : PadResult A → Bool
  | .found _ => false
  | .exhausted => true

private theorem key_result (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (keygenIdeal sk)).isNone =
      failed (evalWithAnswerFn h (padTest (skSeedOf sk) 3 0)) := sorry

private theorem failure_iff {A B : Type} (x : Option A) (r : PadResult B)
    (eq : x.isNone = failed r) : x = none ↔ r = .exhausted := sorry

theorem keygen_none_le (sk : SecretKey) :
    Pr[fun x => x = none | withRandomOracle (keygenIdeal sk)] ≤ (1/2 : ℝ≥0∞)^294 := sorry

/-- Close the domain under every reachable *fixed-tree test*, irrespective
of which positions a particular adversary will ask to sign. -/
def CoversPad (sk : SecretKey) (D : Finset Query) : Prop :=
  ∀ (gd : GoodDigest) (l : Fin D_LAYERS), padEnabled l.val = true →
    footprint (padTest (skSeedOf sk) l.val (htTree l.val gd.posNat)) ⊆ D

abbrev PadGoodH (sk : SecretKey) (h : Hash) := Scheme.PadGood h sk

/-- One unconditional charge under the base table. BUD's marginal and union
are over physical reachable trees, including the single top tree. -/
theorem padBadH_le (sk : SecretKey) (D : Finset Query) (hcover : CoversPad sk D) :
    Pr[fun g => ¬ PadGoodH sk (extend D ∅ g) | tableDraw D] ≤ fr 1 (2^157) := sorry

end
end ShrincsGolfCandidate.M167_2832.SecPadFailure

namespace ShrincsGolfCandidate.M167_2832.SecCircuit

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Scheme Wire SecFrame SecPadFailure PadRows
open ShrincsGolfCandidate.M167_2832.SiteMass
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel (fr fr_le_fr)
open scoped ENNReal

noncomputable section
namespace HiddenPad

def tweak (t : Nat) (u : Node) : Node := u ^^^ BitVec.ofNat 129 t
def sameResidue (m : Nat) (x y : Node) := y.toNat % m == x.toNat % m

/-- Only these two projections of a reduced word are needed for the raw
permutation argument. No uniformity of the high digit is assumed. -/
private theorem low_word (w : BitVec 256) : (merkleNodeOf w).toNat % 2^120 = w.toNat % 2^120 := sorry

private theorem high_word (w : BitVec 256) :
    (merkleNodeOf w).toNat / 2^120 = (w.extractLsb' 128 64).toNat % HI_A := sorry

private theorem red_low_bit (w : BitVec 256) (j : Nat) (hj : j < 120) :
    (merkleNodeOf w).getLsbD j = w.getLsbD j := sorry

private theorem mask_off (w t j : Nat) (ht : t < PAD_TRIALS) (hj : 120 ≤ j) :
    (BitVec.ofNat w t).getLsbD j = false := sorry

private def rawXor (t : Nat) : BitVec 256 ≃ BitVec 256 where
  toFun w := w ^^^ BitVec.ofNat 256 t
  invFun w := w ^^^ BitVec.ofNat 256 t
  left_inv w := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; simp only [BitVec.getLsbD_xor]
    cases w.getLsbD j <;> cases (BitVec.ofNat 256 t).getLsbD j <;> rfl
  right_inv w := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; simp only [BitVec.getLsbD_xor]
    cases w.getLsbD j <;> cases (BitVec.ofNat 256 t).getLsbD j <;> rfl

theorem translate (t : Nat) (ht : t < PAD_TRIALS) :
    𝒮[PadTable.nodeDraw merkleNodeOf >>= fun u => pure (tweak t u)] = 𝒮[PadTable.nodeDraw merkleNodeOf] := sorry

def oldPath (k : TreeKey) (b : PadTable.Block Nat Node (Depth k)) : Fin (Depth k+1) → Node :=
  fun j => (b.2.rev.reverse.head?.map (fun a => nodeAt a.2 j)).getD b.1.pad

def asRecord (k : TreeKey) (b : PadTable.Block Nat Node (Depth k)) : PadRecord k :=
  pack k ⟨b.1.left,oldPath k b,fun j => PadTable.coord (level j) b.1.siblings⟩ b.2

def draws (k : TreeKey) : ProbComp (PadRecord k) :=
  asRecord k <$> PadTable.blockDraw merkleNodeOf (Depth k) tweak (sameResidue (padMod k.1.val))
    (counters PAD_TRIALS 0)

private theorem bind_support {A B : Type} (m : ProbComp A) (f g : A → ProbComp B)
    (eq : ∀ a ∈ support m, 𝒮[f a] = 𝒮[g a]) : 𝒮[m >>= f] = 𝒮[m >>= g] := sorry

private theorem oldest_cons {A : Type} (a : A) (old : List A) {z : A}
    (ho : old.reverse.head? = some z) : (a::old).reverse.head? = some z := sorry

private theorem scan_keeps_oldest {d : Nat} (s : PadTable.Sibs Node d) (start' : Nat → Node)
    (test : Node → Bool) (ts : List Nat) (old : List (PadTable.Attempt Nat Node d))
    {z : PadTable.Attempt Nat Node d} (hz : old.reverse.head? = some z) :
    ∀ r ∈ support (PadTable.scan merkleNodeOf s start' test pure ts old),
      r.rev.reverse.head? = some z := sorry

private theorem afterZero_oldest {d : Nat} (s : PadTable.Sibs Node d) (start' : Nat → Node)
    (test : Node → Bool) (p : PadTable.Path Node d) (ts : List Nat) (r : PadTable.Record
      (PadTable.Attempt Nat Node d)) (hr : r ∈ support (PadTable.afterZero merkleNodeOf s start' test 0 p ts)) :
    r.rev.reverse.head? = some (0,p) := sorry

def tapeOf (k : TreeKey) (v : PadTable.Chain (BitVec 256) Unit (Depth k)) : Tape k :=
  fun j => PadTable.coord (level j) v

def fromBoundary (k : TreeKey) (b : PadTable.Inputs Node (Depth k))
    (v : PadTable.Chain (BitVec 256) Unit (Depth k)) : PadInputs k.1.val :=
  ⟨b.left,nodeAt (PadTable.fromTape merkleNodeOf b.siblings v (tweak 0 b.pad)),
    fun j => PadTable.coord (level j) b.siblings⟩

private theorem tabulate_tape {F : Type} {d : Nat} (v : PadTable.Chain F Unit d) :
    PadTable.tabulate d (fun e => PadTable.coord (level (offset e)) v) = v := sorry

/-- The marginal used by both hidden-input estimates. Boundary words can be
grouped with their ordinary raw producers; the first trial uses that very
tape in sampleRecord. No unseen suffix is returned to the caller. -/
theorem draws_preloaded_law {A : Type} (k : TreeKey) (K : PadRecord k → ProbComp A) :
    𝒮[draws k >>= K] =
    𝒮[PadTable.boundaries merkleNodeOf (Depth k) >>= fun b =>
      PadTable.stackDraw PadTable.wordDraw (Depth k) >>= fun v =>
        sampleRecord (k := k) (fromBoundary k b v) (tapeOf k v) >>= K] := sorry

private theorem present {d : Nat} (j : PadTable.Level d) (s z : Node) (r : PadTable.Record
    (PadTable.Attempt Nat Node d)) (a : PadTable.Attempt Nat Node d) (ha : a ∈ r.rev)
    (he : (PadTable.coord j a.2).1 = (s,z)) : (PadTable.recordReplay r j (s,z)).isSome = true := sorry

private theorem selected_pair (k : TreeKey) (b : PadTable.Block Nat Node (Depth k))
    (hne : b.2.rev ≠ []) :
    PadTable.selectedPair b = some ((asRecord k b).inputs.left,
        (asRecord k b).selectedOrZero.path (Fin.last (Depth k))) := sorry

/-- The selected-or-zero pair is defined on every draw; even immediate
exhaustion of the positive-fuel experiment has a first chronological row. -/
private theorem supported_nonempty (k : TreeKey) {b : PadTable.Block Nat Node (Depth k)}
    (hb : b ∈ support (PadTable.blockDraw merkleNodeOf (Depth k) tweak (sameResidue (padMod k.1.val))
      (counters PAD_TRIALS 0))) : b.2.rev ≠ [] := sorry

theorem byte_uniform (u : Fin 256) :
    Pr[fun x : Node => x.toNat % 256 = u.val | PadTable.nodeDraw merkleNodeOf] = fr 1 256 := sorry

end HiddenPad

/-- A fixed, valid *physical* address in one unopened lower block. -/
theorem HiddenPad.hidden_input_hit_le (b : TreeKeyZ) (j : Col b.val) (s z : Node) :
    Pr[fun r => (recordReplay r (joinZ b.val j s z)).isSome = true | HiddenPad.draws b.val] ≤
      (PAD_TRIALS : ℝ≥0∞) * padPointMass^2 := sorry

/-- SPEC §9 alternative. The ordinary zero pair on exhaustion is already
in the same union. PadTable.fallback_site_charges_fr prices both uses. -/
theorem hidden_pair_hit_le_union (b : TreeKeyZ) (s z : Node) :
    Pr[fun r => (r.inputs.left,r.selectedOrZero.path (Fin.last (Depth b.val))) = (s,z) |
      HiddenPad.draws b.val] ≤ (PAD_TRIALS : ℝ≥0∞) * padPointMass^2 := sorry

/-- The matching-byte predicate and the zero fallback matter here. The
tweak-union bound for an arbitrary predicate has a different constant. -/
theorem HiddenPad.hidden_pair_hit_le (b : TreeKeyZ) (s z : Node) :
    Pr[fun r => (r.inputs.left,r.selectedOrZero.path (Fin.last (Depth b.val))) = (s,z) |
      HiddenPad.draws b.val] ≤ 256 * padPointMass^2 := sorry

end
end ShrincsGolfCandidate.M167_2832.SecCircuit
