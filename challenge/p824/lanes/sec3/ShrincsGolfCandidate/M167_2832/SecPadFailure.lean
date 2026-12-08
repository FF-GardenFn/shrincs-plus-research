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
open Scheme Wire WotsCode Budgets SiteMass SecCircuit SecFrame SecCircuit.PadRows
open ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
open scoped ENNReal

noncomputable section
open Classical in
private theorem footprint_query_step {A : Type} (q : Query) (K : BitVec 256 → OracleComp HashSpec A) :
    footprint (hQuery q >>= K) = insert q (Finset.univ.biUnion fun a => footprint (K a)) := by
  classical
  rfl

-- These are programs (or their entire query domains), not simplification rules.
attribute [local irreducible] searchPadM padNonzeroM ordinaryL3HeapM buildL3HeapM keygenIdeal
  htLeafM htLeafRaw htSubtreeCapM htTreeNode ordinaryL3Heap ordinaryPadInputs
  merkleNodeOf wireH joinZ colSite footprint tableDraw extend

-- Eliminate membership while the set of replies is still a variable.
private theorem cover_insert_union {Q I : Type} [DecidableEq Q] (q : Q) (answers : Finset I)
    (tails : I → Finset Q) (D : Finset Q) (head : q ∈ D) (tail : ∀ a, tails a ⊆ D) :
    insert q (answers.biUnion tails) ⊆ D := by
  intro r hr
  rcases Finset.mem_insert.mp hr with rfl | rest
  · exact head
  · obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp rest
    exact tail a ha

private theorem footprint_query_subset {A : Type} (q : Query) (K : BitVec 256 → OracleComp HashSpec A)
    (D : Finset Query) (head : q ∈ D) (tail : ∀ a, footprint (K a) ⊆ D) :
    footprint (hQuery q >>= K) ⊆ D := by
  classical
  refine Eq.mpr (congrArg (fun S : Finset Query => S ⊆ D) (footprint_query_step q K)) ?_
  apply cover_insert_union
  · exact head
  · exact tail

private theorem counter_succ (n t : Nat) : counters (n+1) t = t :: counters n (t+1) := rfl

private theorem counter_zero (t : Nat) : counters 0 t = [] := rfl

attribute [local irreducible] PadRows.counters

private theorem trial_counters_cons : counters PAD_TRIALS 0 = 0 :: counters (PAD_TRIALS-1) 1 :=
  counter_succ (PAD_TRIALS-1) 0

namespace ColumnRun
open PadTable

abbrev Addr (d : Nat) := Level d → Node × Node → Query

def Separate {d : Nat} (f : Addr d) :=
  ∀ e e' u u', f e u = f e' u' → e = e' ∧ u = u'

def tail {n : Nat} (f : Addr (n+1)) : Addr n := fun e => f (.higher e)

theorem separate_tail {n : Nat} {f : Addr (n+1)} (hf : Separate f) : Separate (tail f) := by
  intro e e' u u' h
  obtain ⟨he,hu⟩ := hf _ _ _ _ h
  exact ⟨by injection he,hu⟩

def actual (k : TreeKey) : Addr (Depth k) := fun e uv => joinZ k (offset e) uv.1 uv.2

theorem actual_separate (k : TreeKey) : Separate (actual k) := by
  intro e e' u v h
  change joinZ k (offset e) u.1 u.2 = joinZ k (offset e') v.1 v.2 at h
  obtain ⟨hs,hl,hr⟩ := joinZ_eq_iff.mp h
  have eq := congrArg (level (n := Depth k)) (colSite_injective k hs)
  exact ⟨(level_offset e).symm.trans (eq.trans (level_offset e')),Prod.ext hl hr⟩

/-- Restriction of a real cache to the complete keys in these columns.
Only the fixed left sibling at each column matters. -/
def Models {d : Nat} (f : Addr d) (s : Sibs Node d) (c : RCache) (old : List (Path Node d)) : Prop :=
  ∀ (e : Level d) z, c (f e (coord e s,z)) = lookup (coord e s,z) (old.map (coord e))

def put : {d : Nat} → Addr d → Path Node d → RCache → RCache
  | 0, _, _, c => c
  | _+1, f, p, c => put (tail f) p.2 (c.cacheQuery (f .here p.1.1) p.1.2)

private theorem put_cons {n : Nat} (f : Addr (n+1)) (uv : Node × Node) (v : Raw)
    (p : Path Node n) (c : RCache) :
    put f ((uv,v),p) c = put (tail f) p (c.cacheQuery (f .here uv) v) := rfl

theorem put_off {d : Nat} (f : Addr d) (p : Path Node d) (c : RCache) {q : Query}
    (off : ∀ e uv, q ≠ f e uv) : put f p c q = c q := by
  revert f p c
  induction d with
  | zero => intro f p c off; rfl
  | succ n ih =>
    intro f p c off
    rw [put,ih (tail f) p.2 _ (fun e uv => off (.higher e) uv),
      QueryCache.cacheQuery_of_ne _ _ (off .here p.1.1)]

theorem put_cell {d : Nat} (f : Addr d) (hf : Separate f) (p : Path Node d) (c : RCache)
    (e : Level d) (uv : Node × Node) :
    put f p c (f e uv) = if uv = (coord e p).1 then some (coord e p).2 else c (f e uv) := by
  revert f hf p c
  induction e with
  | here =>
    intro f hf p c
    have off : ∀ e u, f .here uv ≠ tail f e u := fun e u eq => by
      have impossible : Level.here = Level.higher e := (hf .here (.higher e) _ _ eq).1
      cases impossible
    rw [put,put_off _ _ _ off]
    change (c.cacheQuery (f .here p.1.1) p.1.2) (f .here uv) =
      if uv = p.1.1 then some p.1.2 else c (f .here uv)
    by_cases eq : uv = p.1.1
    · rw [if_pos eq,eq] <;> simp only [QueryCache.cacheQuery,Function.update_self]
    · exact (QueryCache.cacheQuery_of_ne _ _ (fun he => eq (hf .here .here _ _ he).2)).trans
        (if_neg eq).symm
  | higher e ih =>
    intro f hf p c
    have ne : tail f e uv ≠ f .here p.1.1 := fun eq => by
      have impossible : Level.higher e = Level.here := (hf (.higher e) .here _ _ eq).1
      cases impossible
    change put (tail f) p.2 (c.cacheQuery (f .here p.1.1) p.1.2) (tail f e uv) =
      if uv = (coord e p.2).1 then some (coord e p.2).2 else c (tail f e uv)
    rw [ih (tail f) (separate_tail hf) p.2, QueryCache.cacheQuery_of_ne _ _ ne]

theorem models_put {d : Nat} {f : Addr d} {s : Sibs Node d} {c : RCache} {old : List (Path Node d)}
    (hf : Separate f) (hm : Models f s c old) (p : Path Node d) : Models f s (put f p c) (p::old) := by
  intro e z
  rw [put_cell f hf p c e (coord e s,z),List.map_cons,lookup,hm e z]

def pathM : {d : Nat} → Addr d → Sibs Node d → Node → OracleComp HashSpec (Path Node d)
  | 0, _, _, u => pure u
  | _+1, f, s, u => do
    let v ← hQuery (f .here (s.1,u))
    let p ← pathM (tail f) s.2 (merkleNodeOf v)
    pure (((s.1,u),v),p)

theorem eval_pathM {d : Nat} (f : Addr d) (s : Sibs Node d) (h : Hash) (u : Node) :
    evalWithAnswerFn h (pathM f s u) = path merkleNodeOf s (tabulate d (fun e uv => h (f e uv))) u := by
  revert f s u
  induction d with
  | zero => intro f s u; rw [pathM,evalWithAnswerFn_pure] <;> rfl
  | succ n ih =>
    intro f s u
    rw [pathM,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,evalWithAnswerFn_bind,
      ih (tail f) s.2 _,evalWithAnswerFn_pure] <;> rfl

private theorem already (c : RCache) (q : Query) {u : Raw} (hu : c q = some u) :
    c.cacheQuery q u = c := by
  classical
  funext p
  by_cases eq : p = q
  · subst p; simp only [QueryCache.cacheQuery,Function.update_self,hu]
  · exact QueryCache.cacheQuery_of_ne _ _ eq

/-- Equality of programs with their resulting cache, not just equality of
marginal hit probabilities. Repeated operands keep the *old* raw answer. -/
theorem ro_path {d : Nat} (f : Addr d) (hf : Separate f) (s : Sibs Node d)
    (u : Node) (c : RCache) (old : List (Path Node d)) (hm : Models f s c old) :
    roRun (pathM f s u) c =
      drawPath merkleNodeOf s old u >>= fun p => pure (p,put f p c) := by
  revert f hf s u c old
  induction d with
  | zero =>
    intro f hf s u c old hm
    rw [pathM,roRun_pure,drawPath,pure_bind] <;> rfl
  | succ n ih =>
    intro f hf s u c old hm
    let q := f .here (s.1,u)
    have hd : c q = lookup (s.1,u) (old.map Prod.fst) := hm .here u
    have head : roRun (hQuery q) c =
        readCell (old.map Prod.fst) (s.1,u) >>= fun v => pure (v,c.cacheQuery q v) := by
      rw [roRun_hQuery,randomOracle.run_eq,readCell,← hd]
      cases e : c q with
      | none => rfl
      | some v => rw [pure_bind,already c q e]
    have down (v : Raw) : Models (tail f) s.2 (c.cacheQuery q v) (old.map Prod.snd) := by
      intro e z
      have ne : tail f e (coord e s.2,z) ≠ q := fun eq => by
        have impossible : Level.higher e = Level.here := (hf (.higher e) .here _ _ eq).1
        cases impossible
      rw [QueryCache.cacheQuery_of_ne _ _ ne]
      simpa only [List.map_map,Function.comp_def,coord,tail] using hm (.higher e) z
    rw [pathM,roRun_bind,head,drawPath]
    simp only [bind_assoc,pure_bind]
    apply congrArg (fun K => readCell (old.map Prod.fst) (s.1,u) >>= K)
    funext v
    rw [roRun_bind,ih (tail f) (separate_tail hf) s.2 _ _ _ (down v)]
    let finish (p : Path Node n) (c' : RCache) : ProbComp (Path Node (n+1) × RCache) :=
      pure ((((s.1,u),v),p),c')
    have cont : (fun p => finish p (put (tail f) p (c.cacheQuery q v))) =
        (fun p => finish p (put f (((s.1,u),v),p) c)) := by
      funext p
      exact congrArg (finish p) (put_cons f (s.1,u) v p c).symm
    simpa only [bind_assoc,pure_bind,roRun_pure,finish] using
      congrArg (fun K : Path Node n → ProbComp (Path Node (n+1) × RCache) =>
        drawPath merkleNodeOf (c := n) s.2 (old.map Prod.snd) (merkleNodeOf v) >>= K) cont

def historyM (k : TreeKey) (i : PadInputs k.1.val) :
    List Nat → List (AttemptK k) → OracleComp HashSpec (History k)
  | [], old => pure ⟨old,none⟩
  | t::ts, old => do
    let p ← pathM (actual k) (sibs (k := k) i) (start i t)
    if hit i (lastWord p) then pure ⟨(t,p)::old,some (t,p)⟩
    else historyM k i ts ((t,p)::old)

private theorem eval_actual_path (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) (t : Nat) :
    evalWithAnswerFn h (pathM (actual k) (sibs (k := k) i) (start i t)) =
      path merkleNodeOf (sibs (k := k) i) (columns k h) (start i t) :=
  eval_pathM (actual k) (sibs (k := k) i) h (start i t)

theorem eval_historyM (k : TreeKey) (i : PadInputs k.1.val) (h : Hash)
    (ts : List Nat) (old : List (AttemptK k)) :
    evalWithAnswerFn h (historyM k i ts old) =
      replay merkleNodeOf (sibs (k := k) i) (columns k h) (start i) (hit i) ts old := by
  induction ts generalizing old with
  | nil => rw [historyM,evalWithAnswerFn_pure] <;> exact (first_nil _ _).symm
  | cons t ts ih =>
    rw [historyM,evalWithAnswerFn_bind,eval_actual_path]
    generalize hp : path merkleNodeOf (sibs (k := k) i) (columns k h) (start i t) = p
    rw [replay_cons _ _ _ _ _ t ts old p hp]
    by_cases yes : hit i (lastWord p) = true
    · simp only [if_pos yes,evalWithAnswerFn_pure]
    · simpa only [if_neg yes] using ih ((t,p)::old)

theorem ro_history (k : TreeKey) (i : PadInputs k.1.val) (ts : List Nat)
    (old : List (AttemptK k)) (c : RCache) (hm : Models (actual k) (sibs (k := k) i) c (old.map Prod.snd)) :
    (Prod.fst <$> roRun (historyM k i ts old) c) =
      scan merkleNodeOf (sibs (k := k) i) (start i) (hit i) pure ts old := by
  induction ts generalizing c old with
  | nil => rw [historyM,roRun_pure,map_pure,scan_nil]
  | cons t ts ih =>
    rw [historyM,roRun_bind,ro_path _ (actual_separate k) _ _ _ _ hm,scan_cons,map_bind]
    simp only [bind_assoc,pure_bind]
    apply congrArg (fun K => drawPath merkleNodeOf (sibs (k := k) i) (old.map Prod.snd) (start i t) >>= K)
    funext p
    by_cases yes : hit i (lastWord p) = true
    · simp only [if_pos yes,roRun_pure,map_pure]
    · simp only [if_neg yes]
      exact ih _ _ (models_put (old := old.map Prod.snd) (actual_separate k) hm p)

end ColumnRun

private theorem run_fst_law {A : Type} (p q : OracleComp HashSpec A) (c : RCache)
    (he : ∀ h, evalWithAnswerFn h p = evalWithAnswerFn h q) :
    𝒮[Prod.fst <$> roRun p c] = 𝒮[Prod.fst <$> roRun q c] := by
  classical
  let D := footprint p ∪ footprint q
  rw [show (Prod.fst <$> roRun p c) = (simulateQ HashSpec.randomOracle p).run' c by rw [StateT.run'_eq] <;> exact Eq.refl _,
    show (Prod.fst <$> roRun q c) = (simulateQ HashSpec.randomOracle q).run' c by rw [StateT.run'_eq] <;> exact Eq.refl _,
    hashEager p D Finset.subset_union_left,hashEager q D Finset.subset_union_right]
  apply evalSPMF_bind_congr' _; intro g
  rw [he]

private theorem event_of_law {A : Type} (p q : ProbComp A) (P : A → Prop) (law : 𝒮[p] = 𝒮[q]) :
    Pr[P | p] = Pr[P | q] := by
  rw [← probEvent_evalSPMF,law,probEvent_evalSPMF]

private theorem result_exhausted (k : TreeKey) (a : History k) :
    result (k := k) a = .exhausted ↔ a.winner = none := by
  unfold result
  cases a.winner <;> simp only [reduceCtorEq,eq_self]

private theorem scan_event (k : TreeKey) (i : PadInputs k.1.val) (n t : Nat) (old : List (AttemptK k))
    (c : RCache) (hm : ColumnRun.Models (ColumnRun.actual k) (sibs (k := k) i) c (old.map Prod.snd)) :
    Pr[fun z => z.1 = .exhausted | roRun (scanM (k := k) i n t) c] =
      Pr[fun a => a.winner = none |
        PadTable.scan merkleNodeOf (sibs (k := k) i) (start i) (hit i) pure (counters n t) old] := by
  classical
  let p := ColumnRun.historyM k i (counters n t) old
  let g := result (k := k)
  let P := fun r : PadResult (PadSpine k.1.val) => r = .exhausted
  have eq := run_fst_law (scanM (k := k) i n t) (g <$> p) c (fun h => by
    rw [evalWithAnswerFn_map,ColumnRun.eval_historyM]
    exact scan_replayAt k i h n t old)
  let scan := PadTable.scan merkleNodeOf (sibs (k := k) i) (start i) (hit i) pure (counters n t) old
  have hist : Prod.fst <$> roRun p c = scan := ColumnRun.ro_history k i _ old c hm
  calc
    _ = Pr[P | Prod.fst <$> roRun (scanM (k := k) i n t) c] :=
      (probEvent_map (mx := roRun (scanM (k := k) i n t) c) (f := Prod.fst) (q := P)).symm
    _ = Pr[P | Prod.fst <$> roRun (g <$> p) c] := event_of_law _ _ P eq
    _ = Pr[fun a => P (g a) | Prod.fst <$> roRun p c] := by
      rw [roRun_map]
      simp only [probEvent_map,Function.comp_def]
    _ = Pr[fun a => P (g a) | scan] := by rw [hist]
    _ = _ := by
      apply congrArg (fun pred : History k → Prop => Pr[pred | scan])
      funext a
      exact propext (result_exhausted k a)

def padPointMass : ℝ≥0∞ := fr 1 MERKLE_RADIX + fr 1 (2^184)
def residueFloor (m : Nat) : ℝ≥0∞ := fr (2^120 / m) (2^120)

theorem atom_le (x : Node) : Pr[= x | PadTable.nodeDraw merkleNodeOf] ≤ padPointMass := by
  rw [← probEvent_eq_eq_probOutput,PadTable.nodeDraw,bind_pure_comp,probEvent_map]
  exact probEvent_uniform_merkleNodeOf_le x

-- Count the fibre with an abstract word width and abstract block counts.
-- Conversion never needs the elements of a finite type of 256-bit words.
private theorem uniform_fibre_lower (w H B L : Nat) (P : BitVec w → Prop) [DecidablePred P]
    (positive : L ≠ 0) (size : 2^w = H*L) (embed : Fin H × Fin B → {x : BitVec w // P x})
    (inj : Function.Injective embed) :
    fr B L ≤ Pr[P | ($ᵗ BitVec w : ProbComp (BitVec w))] := by
  have count : H*B ≤ Fintype.card {x : BitVec w // P x} := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective embed inj
  rw [probEvent_uniformSample, ← Fintype.card_subtype, card_bitVec_any]
  change fr B L ≤ fr (Fintype.card {x : BitVec w // P x}) (2^w)
  apply fr_le_fr positive (Nat.ne_of_gt (Nat.two_pow_pos w))
  calc B*2^w = (H*B)*L := by rw [size]; ac_rfl
       _ ≤ _ := Nat.mul_le_mul_right L count

-- Keep the width, the field sizes and the reducer abstract while constructing
-- the injection. In particular, none of the Fin types below has a closed size.
private theorem uniform_blocks_residue (w H L : Nat) (hL : 0 < L) (size : 2^w = H*L)
    (bias : Nat → Nat) (value : BitVec w → Nat)
    (fields : ∀ x : BitVec w, value x = x.toNat % L + bias (x.toNat / L))
    (m : Nat) (hm : 0 < m) (r : Nat) (hr : r < m) :
    fr (L/m) L ≤ Pr[fun x => value x % m = r | ($ᵗ BitVec w : ProbComp (BitVec w))] := by
  let shift (h : Nat) := (r + m - bias h % m) % m
  have hshift (h : Nat) : (shift h + bias h) % m = r := by
    have hb := Nat.mod_lt (bias h) hm
    calc (shift h + bias h) % m = (r + m - bias h % m + bias h % m) % m := by
           unfold shift; simp only [Nat.mod_add_mod,Nat.add_mod_mod]
         _ = r := by rw [show r + m - bias h % m + bias h % m = r+m by omega,
                            Nat.add_mod_right,Nat.mod_eq_of_lt hr]
  let low (h j : Nat) := m*j + shift h
  have hlow {j : Nat} (hj : j < L/m) (h : Nat) : low h j < L := by
    have hs := Nat.mod_lt (r + m - bias h % m) hm
    calc low h j < m * (j+1) := by dsimp only [low,shift]; rw [Nat.mul_succ]; omega
         _ ≤ m * (L/m) := Nat.mul_le_mul_left _ hj
         _ ≤ L := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  let word (x : Fin H × Fin (L/m)) := BitVec.ofNat w (L*x.1.val + low x.1.val x.2.val)
  have hw (x : Fin H × Fin (L/m)) : (word x).toNat = L*x.1.val + low x.1.val x.2.val := by
    unfold word
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    calc L*x.1.val + low x.1.val x.2.val < L*(x.1.val+1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left (hlow x.2.isLt _) _
         _ ≤ L*H := Nat.mul_le_mul_left _ x.1.isLt
         _ = 2^w := (Nat.mul_comm L H).trans size.symm
  have hlo (x : Fin H × Fin (L/m)) : (word x).toNat % L = low x.1.val x.2.val := by
    rw [hw,Nat.mul_add_mod,Nat.mod_eq_of_lt (hlow x.2.isLt _)]
  have hhi (x : Fin H × Fin (L/m)) : (word x).toNat / L = x.1.val := by
    rw [hw,Nat.mul_add_div hL,Nat.div_eq_of_lt (hlow x.2.isLt _),Nat.add_zero]
  have good (x : Fin H × Fin (L/m)) : value (word x) % m = r := by
    rw [fields (word x),hlo x,hhi x]
    change (m*x.2.val + shift x.1.val + bias x.1.val) % m = r
    rw [Nat.add_assoc,Nat.mul_add_mod,hshift]
  let embed (x : Fin H × Fin (L/m)) : {a : BitVec w // value a % m = r} :=
    ⟨word x,good x⟩
  have inject : Function.Injective embed := by
    rintro ⟨h,j⟩ ⟨h',j'⟩ eq
    have e : word (h,j) = word (h',j') := congrArg Subtype.val eq
    have eh := congrArg (fun a : BitVec w => a.toNat / L) e
    rw [hhi,hhi] at eh
    have hEq : h = h' := Fin.ext eh
    subst h'
    have ej := congrArg (fun a : BitVec w => a.toNat % L) e
    rw [hlo,hlo] at ej
    change m*j.val + shift h.val = m*j'.val + shift h.val at ej
    exact congrArg (Prod.mk h) (Fin.ext (Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel ej)))
  exact uniform_fibre_lower w H (L/m) L (fun x => value x % m = r) (Nat.ne_of_gt hL) size embed inject

private def merkle_block_bias (h : Nat) : Nat := (h / 2^8 % 2^64 % HI_A) * 2^120

private theorem merkle_block_fields (x : BitVec 256) :
    (merkleNodeOf x).toNat = x.toNat % 2^120 + merkle_block_bias (x.toNat / 2^120) := by
  have widths : (2 : Nat)^120 * 2^8 = 2^128 := (pow_add (2 : Nat) 120 8).symm
  rw [merkleNodeOf_toNat,toNat_extract x 0 120,toNat_extract x 128 64,pow_zero,Nat.div_one,
    merkle_block_bias,Nat.div_div_eq_div_mul,widths]

private theorem nodeDraw_event {N : Type} (red : PadTable.Raw → N) (P : N → Prop) :
    Pr[P | PadTable.nodeDraw red] = Pr[fun x => P (red x) | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  calc _ = Pr[P ∘ red | PadTable.wordDraw] := by rw [PadTable.nodeDraw,bind_pure_comp,probEvent_map]
       _ = _ := by rw [PadTable.wordDraw,Function.comp_def]

/-- For each high part and each *complete* block of m consecutive low
words, choose the unique low word with the requested residue. There need
not be a complete block at the end; the top modulus does not divide 2^120. -/
theorem residue_floor (m : Nat) (hm : 0 < m) (r : Nat) (hr : r < m) :
    residueFloor m ≤ Pr[fun v : Node => v.toNat % m = r | PadTable.nodeDraw merkleNodeOf] := by
  rw [residueFloor,nodeDraw_event]
  exact uniform_blocks_residue 256 (2^136) (2^120) (Nat.two_pow_pos 120) (pow_add (2 : Nat) 136 120)
    merkle_block_bias (fun x => (merkleNodeOf x).toNat) merkle_block_fields m hm r hr

private theorem base_le (l : Nat) (i : PadInputs l) :
    residueFloor (padMod l) ≤ Pr[fun v => hit i v = true | PadTable.nodeDraw merkleNodeOf] := by
  have hm : 0 < padMod l := by unfold padMod; split <;> decide
  simpa only [hit,beq_iff_eq] using residue_floor (padMod l) hm _ (Nat.mod_lt i.left.toNat hm)

private theorem small_atom : ((PAD_TRIALS+1 : Nat) : ℝ≥0∞)*padPointMass ≤ 1 := by
  have hm : MERKLE_RADIX ≠ 0 := by norm_num [MERKLE_RADIX,HI_A,LO_A]
  have hp : (2^184 : Nat) ≠ 0 := pow_ne_zero _ (by decide)
  rw [padPointMass,fr_add hm hp]
  have scale (n a b : Nat) : (n : ℝ≥0∞)*fr a b = fr (n*a) b := by
    simp only [fr,Nat.cast_mul,div_eq_mul_inv,mul_assoc]
  rw [scale]
  calc _ ≤ fr 1 1 := by
         apply fr_le_fr (Nat.mul_ne_zero hm hp) (by decide)
         norm_num [MERKLE_RADIX,HI_A,LO_A,PAD_TRIALS]
       _ = 1 := by simp only [fr,Nat.cast_one,div_one]

private theorem rate_eq (d m : Nat) (hd : 0 < d) (hd' : d ≤ 4) :
    PadTable.hitRate (d-1) PAD_TRIALS padPointMass (residueFloor m) = ENNReal.ofReal (padHit d m) := by
  have ha : 0 ≤ padAtom := by unfold padAtom; positivity
  have hr : 0 ≤ 1 - ((d-1 : Nat) : ℝ) * ((PAD_TRIALS+1 : Nat) : ℝ) * padAtom := by
    have hn : ((d-1 : Nat) : ℝ) ≤ 3 := by exact_mod_cast (show d-1 ≤ 3 by omega)
    apply sub_nonneg.mpr
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_right hn (show 0 ≤ ((PAD_TRIALS+1 : Nat) : ℝ)*padAtom by positivity)).trans ?_
    norm_num [padAtom,MERKLE_RADIX,HI_A,LO_A,PAD_TRIALS]
  let u : ℝ := ((d-1 : Nat) : ℝ)
  let v : ℝ := ((PAD_TRIALS+1 : Nat) : ℝ)
  have hu : 0 ≤ u := Nat.cast_nonneg _
  have hv : 0 ≤ v := Nat.cast_nonneg _
  have H : ENNReal.ofReal padAtom = padPointMass := by
    have hm : (0 : ℝ) < MERKLE_RADIX := by norm_num [MERKLE_RADIX,HI_A,LO_A]
    have h2 : (0 : ℝ) < 2^184 := by positivity
    rw [padAtom,ENNReal.ofReal_add (div_nonneg zero_le_one hm.le) (div_nonneg zero_le_one h2.le),
      ENNReal.ofReal_div_of_pos hm,ENNReal.ofReal_div_of_pos h2,ENNReal.ofReal_one,
      ENNReal.ofReal_natCast,ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] <;>
      simp only [padPointMass,fr,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  have F : ENNReal.ofReal (((2^120/m : Nat) : ℝ)/(2:ℝ)^120) = residueFloor m := by
    rw [ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ) < 2^120),ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] <;>
      simp only [residueFloor,fr,Nat.cast_pow,Nat.cast_ofNat]
  change _ = ENNReal.ofReal ((1-u*v*padAtom) * (((2^120/m : Nat) : ℝ)/(2:ℝ)^120))
  rw [ENNReal.ofReal_mul hr,ENNReal.ofReal_sub _ (mul_nonneg (mul_nonneg hu hv) ha),
    ENNReal.ofReal_one,ENNReal.ofReal_mul (mul_nonneg hu hv),ENNReal.ofReal_mul hu,H,F] <;>
    simp only [u,v,PadTable.hitRate,ENNReal.ofReal_natCast,mul_assoc]


theorem start_injective {l : Nat} (i : PadInputs l) {t u : Nat} (ht : t < PAD_TRIALS)
    (hu : u < PAD_TRIALS) (he : start i t = start i u) : t = u := by
  have undo (x : Node) : i.basePath 0 ^^^ (i.basePath 0 ^^^ x) = x := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_xor]
    cases (i.basePath 0).getLsbD j <;> cases x.getLsbD j <;> rfl
  have e := congrArg (fun x : Node => i.basePath 0 ^^^ x) he
  simp only [start,undo] at e
  have cap : PAD_TRIALS ≤ 2^129 := by norm_num [PAD_TRIALS]
  simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ht.trans_le cap),
    Nat.mod_eq_of_lt (hu.trans_le cap)] using congrArg BitVec.toNat e

private theorem distinct_starts {l : Nat} (i : PadInputs l) (n t : Nat) (hb : t+n ≤ PAD_TRIALS) :
    ((counters n t).map (start i)).Nodup := by
  induction n generalizing t with
  | zero => rw [counter_zero]; exact List.nodup_nil
  | succ n ih =>
    rw [counter_succ,List.map_cons,List.nodup_cons]
    refine ⟨?_,ih _ (by omega)⟩
    intro hm
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp hm
    have hu' := mem_counters.mp hu
    have := start_injective i (by omega : u < PAD_TRIALS) (by omega : t < PAD_TRIALS) eq
    omega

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

private theorem depth_bounds (k : TreeKey) : 0 < Depth k ∧ Depth k ≤ 4 := by
  obtain ⟨⟨l,hl⟩,tr⟩ := k
  change l < 4 at hl
  change 0 < padJoins l ∧ padJoins l ≤ 4
  interval_cases l <;> decide

private theorem abstract_tail (d : Nat) (hd : 0 < d) (s : PadTable.Sibs Node d)
    (start' : Nat → Node) (test : Node → Bool) (ts : List Nat) (seen : List (PadTable.Attempt Nat Node d))
    (m : Nat) (base : residueFloor m ≤ Pr[fun v => test v = true | PadTable.nodeDraw merkleNodeOf])
    (cap : seen.length + ts.length ≤ PAD_TRIALS) (distinct : (ts.map start').Nodup)
    (fresh : ∀ u ∈ ts, start' u ∉ bottomRights (seen.map Prod.snd)) :
    Pr[fun a => a.winner = none | PadTable.scan merkleNodeOf s start' test pure ts seen] ≤
      (1 - PadTable.hitRate (d-1) PAD_TRIALS padPointMass (residueFloor m))^ts.length := by
  cases d with
  | zero => exact (Nat.lt_irrefl _ hd).elim
  | succ j =>
    exact PadTable.searchLoss_le merkleNodeOf j PAD_TRIALS s start' test padPointMass (residueFloor m)
      atom_le base small_atom ts seen cap distinct fresh

theorem searchLoss_leZ {k : TreeKey} (i : PadInputs k.1.val) (n t : Nat) (seen : List (AttemptK k))
    (c : RCache) (clean : CleanZ (k := k) i t seen c) (bound : t+n ≤ PAD_TRIALS) :
    Pr[fun z => z.1 = .exhausted | roRun (nonzeroScan (k := k) i n t) c] ≤
      (1-ENNReal.ofReal (padHit (Depth k) (padMod k.1.val)))^n := by
  rw [scan_event k i n t seen c clean.cache]
  have hd := depth_bounds k
  have h := abstract_tail (Depth k) hd.1 (sibs (k := k) i) (start i) (hit i) (counters n t)
    seen _ (base_le _ i) (by rw [counters_length]; have := clean.count; omega)
    (distinct_starts i n t bound) (fun u hu => clean.fresh u (mem_counters.mp hu).1 (by
      have := (mem_counters.mp hu).2; omega))
  rwa [rate_eq _ _ hd.1 hd.2,counters_length] at h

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

-- Observe only what feeds the search. In particular, a zero digit vector
-- need not be a valid signature codeword: it merely splits a full chain at
-- its end. No saved chain or authentication path is used by this probe.
private def walkView (x : HtSubOut × Captures) : Node × Captures := (x.1.1,x.2)

private def joinView (h : Hash) (l u n base : Nat) (x y : Node × Captures) : Node × Captures :=
  let v := merkleNodeOf (h (wireH l u (base / 2^(n+1)) n x.1 y.1))
  (v, x.2 ++ y.2 ++ capturePadNode l (n+1) base v)

private theorem walkView_step (h : Hash) (s : BitVec 128) (l u n base : Nat) (a : Node) :
    let walk := htSubtreeCapM s l u 0 (fun _ => 0) 1 a
    walkView (evalWithAnswerFn h (walk (n+1) base)) =
      joinView h l u n base (walkView (evalWithAnswerFn h (walk n base)))
        (walkView (evalWithAnswerFn h (walk n (base+2^n)))) := by
  dsimp only
  conv_lhs => rw [htSubtreeCapM]
  rcases ex : evalWithAnswerFn h (htSubtreeCapM s l u 0 (fun _ => 0) 1 a n base) with ⟨⟨x,ax,sx⟩,cx⟩
  rcases ey : evalWithAnswerFn h (htSubtreeCapM s l u 0 (fun _ => 0) 1 a n (base+2^n)) with ⟨⟨y,ay,sy⟩,cy⟩
  simp only [evalWithAnswerFn_bind,ex,ey,evalWithAnswerFn_hQuery]
  split_ifs <;> rw [evalWithAnswerFn_pure] <;> rfl

private theorem zero_digit_bound (l : Nat) :
    ∀ v : WotsDigits, some (fun _ : Fin 22 => (0 : Fin 64)) = some v →
      ∀ c < htL l, wotsNat v c ≤ htW l - 1 := by
  intro v hv c hc
  have he := Option.some.inj hv
  subst v
  have h22 : c < 22 := hc.trans_le (WotsCode.htL_le_22 l)
  simp only [wotsNat,dif_pos h22] <;> exact Nat.zero_le _

private theorem walkView_leaf (h : Hash) (s : BitVec 128) (l u j : Nat) :
    walkView (evalWithAnswerFn h (htSubtreeCapM s l u 0 (fun _ => 0) 1
      (htTreeNode h s l u 0 1) 0 j)) = (htTreeNode h s l u 0 j,[]) := by
  rw [htSubtreeCapM,evalWithAnswerFn_bind,evalWithAnswerFn_pure,htSubtreeM]
  by_cases hs : j = 1
  · subst j; rw [if_pos rfl,evalWithAnswerFn_pure] <;> rfl
  rw [if_neg hs]
  by_cases hl : j < htN l
  · rw [if_pos hl]
    have root : htTreeNode h s l u 0 j = merkleNodeOf (htLeafRaw h s l u j) := by
      rw [htTreeNode,if_pos hl]
    by_cases ht : j = 0
    · rw [if_pos ht,evalWithAnswerFn_bind,eval_htLeafM_spec _ _ _ _ _ _ (zero_digit_bound l),
        evalWithAnswerFn_pure,root] <;> rfl
    · rw [if_neg ht,evalWithAnswerFn_bind,eval_htLeafM_spec _ _ _ _ _ none (fun _ e => by cases e),
        evalWithAnswerFn_pure,root] <;> rfl
  · rw [if_neg hl,evalWithAnswerFn_bind,htPadLeafM,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,
        evalWithAnswerFn_hQuery,evalWithAnswerFn_pure,htTreeNode,if_neg hl] <;> rfl

private theorem joinView_nodes (h : Hash) (s : BitVec 128) (l u n j : Nat) :
    let N := htTreeNode h s l u
    let V := fun k i => (N k i,capturedAt N (capturePlan l k i))
    joinView h l u n (j*2^(n+1)) (V n (2*j)) (V n (2*j+1)) = V (n+1) j := by
  dsimp only
  let N := htTreeNode h s l u
  have idx : j*2^(n+1) / 2^(n+1) = j := Nat.mul_div_cancel _ (by positivity)
  have parent : merkleNodeOf (h (wireH l u j n (N n (2*j)) (N n (2*j+1)))) = N (n+1) j := by
    unfold N; conv_rhs => rw [htTreeNode]
  have cap : capturePadNode l (n+1) (j*2^(n+1)) (N (n+1) j) =
      capturedAt N (if wantCapture l (n+1) j then [(n+1,j)] else []) := by
    unfold capturePadNode
    rw [idx]
    change (if wantCapture l (n+1) j then [((n+1,j),N (n+1) j)] else []) = _
    by_cases hw : wantCapture l (n+1) j <;> simp only [hw,if_true,if_false,capturedAt,List.map_cons,List.map_nil]
  unfold joinView
  rw [idx,parent]
  change (N (n+1) j, capturedAt N (capturePlan l n (2*j)) ++
    capturedAt N (capturePlan l n (2*j+1)) ++ capturePadNode l (n+1) (j*2^(n+1)) (N (n+1) j)) =
    (N (n+1) j,capturedAt N (capturePlan l (n+1) j))
  rw [cap]
  simp only [capturePlan,capturedAt,List.map_append]

private theorem walkView_nodes (h : Hash) (s : BitVec 128) (l u : Nat) (n j : Nat) :
    let N := htTreeNode h s l u
    walkView (evalWithAnswerFn h (htSubtreeCapM s l u 0 (fun _ => 0) 1 (N 0 1) n (j*2^n))) =
      (N n j,capturedAt N (capturePlan l n j)) := by
  induction n generalizing j with
  | zero =>
    simpa only [pow_zero,Nat.mul_one,capturePlan,capturedAt,List.map_nil] using walkView_leaf h s l u j
  | succ n ih =>
    have left : j*2^(n+1) = (2*j)*2^n := by rw [pow_succ]; ac_rfl
    have right : j*2^(n+1)+2^n = (2*j+1)*2^n := by rw [left,Nat.add_mul,Nat.one_mul]
    have xl := ih (2*j)
    have xr := ih (2*j+1)
    rw [← left] at xl
    rw [← right] at xr
    dsimp only
    rw [walkView_step,xl,xr]
    exact joinView_nodes h s l u n j

private def collectInputs (l : Nat) (x y : OracleComp HashSpec (HtSubOut × Captures)) :
    OracleComp HashSpec (PadInputs l) := do
  let (_,xs) ← x
  let (_,ys) ← y
  pure (PadInputs.ofNodes l (fun d j => ((xs ++ ys).lookup (d,j)).getD 0))

private theorem eval_collectInputs (h : Hash) (l : Nat) (x y : OracleComp HashSpec (HtSubOut × Captures)) :
    evalWithAnswerFn h (collectInputs l x y) =
      PadInputs.ofNodes l (fun d j =>
        (((evalWithAnswerFn h x).2 ++ (evalWithAnswerFn h y).2).lookup (d,j)).getD 0) := by
  rcases hx : evalWithAnswerFn h x with ⟨ox,xs⟩
  rcases hy : evalWithAnswerFn h y with ⟨oy,ys⟩
  simp only [collectInputs,evalWithAnswerFn_bind,hx,hy,evalWithAnswerFn_pure]

private theorem eval_lower_inputs (h : Hash) (s : BitVec 128) (l u : Nat)
    (lower : l ≠ 3) (live : 1 < htN l) (en : padEnabled l = true) :
    evalWithAnswerFn h (ordinaryPadInputsM s l u) = ordinaryPadInputs h s l u := by
  let n := htHeight l - 1
  let N := htTreeNode h s l u
  let C := fun j => capturedAt N (capturePlan l n j)
  let walk (a : Node) := htSubtreeCapM s l u 0 (fun _ => 0) 1 a n
  have sibling : merkleNodeOf (htLeafRaw h s l u 1) = N 0 1 := by
    unfold N; rw [htTreeNode,if_pos live]
  have xl : (evalWithAnswerFn h (walk (N 0 1) 0)).2 = C 0 := by
    simpa only [Nat.zero_mul,walkView] using congrArg Prod.snd (walkView_nodes h s l u n 0)
  have xr : (evalWithAnswerFn h (walk (N 0 1) (2^n))).2 = C 1 := by
    simpa only [Nat.one_mul,walkView] using congrArg Prod.snd (walkView_nodes h s l u n 1)
  rw [ordinaryPadInputsM,if_neg lower,evalWithAnswerFn_bind,
    eval_htLeafM_spec h s l u 1 none (fun _ e => by cases e)]
  change evalWithAnswerFn h (collectInputs l (walk (merkleNodeOf (htLeafRaw h s l u 1)) 0)
    (walk (merkleNodeOf (htLeafRaw h s l u 1)) (2^n))) = _
  rw [sibling,eval_collectInputs,xl,xr]
  exact captured_halves_inputs h s l u en

private theorem eval_top_inputs (h : Hash) (s : BitVec 128) :
    evalWithAnswerFn h (ordinaryPadInputsM s 3 0) = ordinaryPadInputs h s 3 0 := by
  rw [ordinaryPadInputsM,if_pos rfl,evalWithAnswerFn_map,eval_ordinaryL3HeapM_heap]
  exact Scheme.heapInputs_ordinary h s

attribute [local irreducible] ordinaryPadInputsM

private theorem eval_padTest (h : Hash) (s : BitVec 128) (l u : Nat)
    (hl : l < 4) (en : padEnabled l = true) (top : l = 3 → u = 0) :
    evalWithAnswerFn h (padTest s l u) = padOutcome h s l u := by
  have inputs : evalWithAnswerFn h (ordinaryPadInputsM s l u) = ordinaryPadInputs h s l u := by
    by_cases ht : l = 3
    · have hu := top ht
      subst l; subst u
      exact eval_top_inputs h s
    · have live : 1 < htN l := by interval_cases l <;> decide
      exact eval_lower_inputs h s l u ht live en
  rw [padTest,evalWithAnswerFn_bind,inputs,eval_searchPadM_ordinary h s l u en]

-- padTest abbreviates a bind; both programs in the bind are already protected.
attribute [local irreducible] padHit

private theorem tail_ofReal (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (n : Nat) :
    ENNReal.ofReal ((1-x)^n) = (1-ENNReal.ofReal x)^n := by
  rw [ENNReal.ofReal_pow (sub_nonneg.mpr hx'),ENNReal.ofReal_sub 1 hx,ENNReal.ofReal_one]

private theorem enabled_rate_bounds (l : Nat) (hl : l < 4) (en : padEnabled l = true) :
    0 ≤ padHit (padJoins l) (padMod l) ∧ padHit (padJoins l) (padMod l) ≤ 1 := by
  have top : 0 ≤ padHit 2 161 ∧ padHit 2 161 ≤ 1 := by
    constructor <;> linarith [padHit_top_bounds.1,padHit_top_bounds.2]
  have low : 0 ≤ padHit 4 256 ∧ padHit 4 256 ≤ 1 := by
    constructor <;> linarith [padHit_lower_bounds.1,padHit_lower_bounds.2]
  interval_cases l <;> first
    | exact low
    | exact top
    | (change false = true at en; cases en)

theorem physical_exhaustion_leZ (seed : BitVec 128) (k : TreeKey) (hk : searched k) :
    Pr[fun r => r = .exhausted | withRandomOracle (padTest seed k.1.val k.2.val)] ≤
      (1-ENNReal.ofReal (padHit (Depth k) (padMod k.1.val)))^(PAD_TRIALS-1) := by
  classical
  obtain ⟨en,p,hp⟩ := hk
  have hl : k.1.val < 4 := k.1.isLt
  have hu : k.2.val < 2^64 := by rw [← hp]; exact Budgets.htTree_lt (htPosToNat_lt p)
  have top (e : k.1.val = 3) : k.2.val = 0 := by
    rw [← hp,e]
    change htPosToNat p / 2^38 = 0
    exact Nat.div_eq_of_lt (htPosToNat_lt p)
  have law := expectedValue_withRandomOracle_congr (padTest seed k.1.val k.2.val)
    (padProbe seed k.1.val k.2.val) (fun h =>
      (eval_padTest h seed _ _ hl en top).trans (eval_padProbe h seed hl en hu top).symm) exhaustion
  have bounds := enabled_rate_bounds k.1.val hl en
  have tail := padProbe_tail seed hl en hu top
  rw [tail_ofReal _ bounds.1 bounds.2] at tail
  rw [← expectedValue_ite_one]
  have indicator : (fun r : PadResult (PadSpine k.1.val) =>
      if r = .exhausted then (1 : ℝ≥0∞) else 0) = exhaustion := by
    funext r
    cases r with
    | exhausted => exact if_pos rfl
    | found w => exact if_neg (fun e => by cases e)
  rw [indicator,law]
  exact tail

private theorem ofReal_half_pow (n : Nat) :
    ENNReal.ofReal ((1/2 : ℝ)^n) = (1/2 : ℝ≥0∞)^n := by
  rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2),
    ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]

theorem top_exhaustion_leZ (seed : BitVec 128) :
    Pr[fun r => r = .exhausted | withRandomOracle (padTest seed 3 0)] ≤ (1/2 : ℝ≥0∞)^294 := by
  have tail := physical_exhaustion_leZ seed topKey searched_topKey
  have bounds := enabled_rate_bounds 3 (by decide) (by decide)
  have e := ENNReal.ofReal_le_ofReal Budgets.padTail_top_lt.le
  rw [tail_ofReal (padHit 2 161) bounds.1 bounds.2,ofReal_half_pow] at e
  exact tail.trans e

theorem lower_exhaustion_leZ (seed : BitVec 128) (b : TreeKeyZ) :
    Pr[fun r => r = .exhausted | withRandomOracle (padTest seed b.val.1.val b.val.2.val)] ≤
      (1-ENNReal.ofReal (padHit 4 256))^(PAD_TRIALS-1) := by
  have hh : Depth b.val = 4 ∧ padMod b.val.1.val = 256 := TreeKeyZ.shape b
  simpa only [hh.1,hh.2] using physical_exhaustion_leZ seed b.val b.property.1

/-- Transfer a fixed physical test to any finite table covering its footprint. -/
theorem test_marginal {A : Type} (p : OracleComp HashSpec A) (P : A → Prop) (D : Finset Query)
    (cover : footprint p ⊆ D) :
    Pr[P | withRandomOracle p] = Pr[fun g => P (evalWithAnswerFn (extend D ∅ g) p) | tableDraw D] := by
  change Pr[P | (simulateQ HashSpec.randomOracle p).run' ∅] = _
  rw [← probEvent_evalSPMF,hashEager p D cover ∅,probEvent_evalSPMF,bind_pure_comp,probEvent_map,
    Function.comp_def]

private def failed {A : Type} : PadResult A → Bool
  | .found _ => false
  | .exhausted => true

private theorem key_result (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (keygenIdeal sk)).isNone =
      failed (evalWithAnswerFn h (padTest (skSeedOf sk) 3 0)) := by
  have search := eval_padTest h (skSeedOf sk) 3 0 (by decide) (by decide) (fun _ => rfl)
  rw [search,eval_keygenIdeal]
  cases padOutcome h (skSeedOf sk) 3 0 <;> rfl

private theorem failure_iff {A B : Type} (x : Option A) (r : PadResult B)
    (eq : x.isNone = failed r) : x = none ↔ r = .exhausted := by
  cases x <;> cases r <;> simp_all [failed]

theorem keygen_none_le (sk : SecretKey) :
    Pr[fun x => x = none | withRandomOracle (keygenIdeal sk)] ≤ (1/2 : ℝ≥0∞)^294 := by
  let p := padTest (skSeedOf sk) 3 0
  let D := footprint (keygenIdeal sk) ∪ footprint p
  refine le_trans ?_ (top_exhaustion_leZ (skSeedOf sk))
  rw [test_marginal (keygenIdeal sk) _ D Finset.subset_union_left,
      test_marginal p _ D Finset.subset_union_right]
  exact probEvent_mono fun g _ hx => (failure_iff _ _ (key_result (extend D ∅ g) sk)).mp hx

/-- Close the domain under every reachable *fixed-tree test*, irrespective
of which positions a particular adversary will ask to sign. -/
def CoversPad (sk : SecretKey) (D : Finset Query) : Prop :=
  ∀ (gd : GoodDigest) (l : Fin D_LAYERS), padEnabled l.val = true →
    footprint (padTest (skSeedOf sk) l.val (htTree l.val gd.posNat)) ⊆ D

abbrev PadGoodH (sk : SecretKey) (h : Hash) := Scheme.PadGood h sk

private theorem good_congr (sk : SecretKey) (D : Finset Query) (cover : CoversPad sk D)
    (h h' : Hash) (agree : ∀ q ∈ D, h q = h' q) : PadGoodH sk h ↔ PadGoodH sk h' := by
  have same (gd : GoodDigest) (l : Fin D_LAYERS) (en : padEnabled l.val = true) :
      padOutcome h (skSeedOf sk) l.val (htTree l.val gd.posNat) =
      padOutcome h' (skSeedOf sk) l.val (htTree l.val gd.posNat) := by
    have top (e : l.val = 3) : htTree l.val gd.posNat = 0 := by
      rw [e]
      exact Nat.div_eq_of_lt (htPosToNat_lt gd.htPos)
    rw [← eval_padTest h _ _ _ l.isLt en top, ← eval_padTest h' _ _ _ l.isLt en top]
    exact eval_eq_of_footprint _ h h' (fun q hq => agree q (cover gd l en hq))
  constructor
  · intro ok gd l en; rw [← same gd l en]; exact ok gd l en
  · intro ok gd l en; rw [same gd l en]; exact ok gd l en

-- Read an arbitrary list of keys. The proofs use a variable list; no
-- expression for D, its size, or the budget lane's Q_pad is ever traversed.
private def readKeys : List Query → Hash → OracleComp HashSpec Hash
  | [], init => pure init
  | q::qs, init => hQuery q >>= fun a => readKeys qs (Function.update init q a)

private theorem readKeys_agree (h init : Hash) (qs : List Query) (r : Query) :
    evalWithAnswerFn h (readKeys qs init) r = if r ∈ qs then h r else init r := by
  induction qs generalizing init with
  | nil => simp only [readKeys,evalWithAnswerFn_pure,List.not_mem_nil,if_false]
  | cons q qs ih =>
    rw [readKeys,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,ih]
    by_cases inside : r ∈ qs
    · rw [if_pos inside,if_pos (List.mem_cons_of_mem q inside)]
    · rw [if_neg inside]
      by_cases same : r = q
      · subst r; rw [Function.update_self,if_pos List.mem_cons_self]
      · rw [Function.update_of_ne same,if_neg (fun he => (List.mem_cons.mp he).elim same inside)]

private theorem footprint_readKeys (qs : List Query) (init : Hash) (D : Finset Query)
    (sub : ∀ q ∈ qs, q ∈ D) : footprint (readKeys qs init) ⊆ D := by
  classical
  induction qs generalizing init with
  | nil =>
    rw [readKeys]; unfold footprint; exact Finset.empty_subset _
  | cons q qs ih =>
    rw [readKeys]
    exact footprint_query_subset q (fun a => readKeys qs (Function.update init q a)) D
      (sub q List.mem_cons_self)
      (fun a => ih (Function.update init q a) (fun v hv => sub v (List.mem_cons_of_mem q hv)))

attribute [local irreducible] readKeys

private theorem cylinder_marginal (D E : Finset Query) (sub : D ⊆ E) (P : Hash → Prop)
    (locality : ∀ h h' : Hash, (∀ q ∈ D, h q = h' q) → (P h ↔ P h')) :
    Pr[P | withRandomOracle (readKeys D.toList (fun _ => 0))] =
      Pr[fun g => P (extend E ∅ g) | tableDraw E] := by
  classical
  have cover := footprint_readKeys D.toList (fun _ => 0) E
    (fun q hq => sub (Finset.mem_toList.mp hq))
  rw [test_marginal _ P E cover]
  apply congrArg (fun pred : (E → BitVec 256) → Prop => Pr[pred | tableDraw E])
  funext g
  exact propext (locality _ _ (fun q hq =>
    (readKeys_agree _ _ _ q).trans (if_pos (Finset.mem_toList.mpr hq))))

private theorem fr_one_two_pow (n : Nat) : fr 1 (2^n) = (1/2 : ℝ≥0∞)^n := by
  simp only [fr,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,one_div,ENNReal.inv_pow]

/-- One unconditional charge under the base table. BUD's marginal and union
are over physical reachable trees, including the single top tree. -/
theorem padBadH_le (sk : SecretKey) (D : Finset Query) (hcover : CoversPad sk D) :
    Pr[fun g => ¬ PadGoodH sk (extend D ∅ g) | tableDraw D] ≤ fr 1 (2^157) := by
  classical
  let E := D ∪ Q_pad sk
  let P := fun h : Hash => ¬ PadGoodH sk h
  have loc : ∀ h h', (∀ q ∈ D, h q = h' q) → (P h ↔ P h') :=
    fun h h' agree => not_congr (good_congr sk D hcover h h' agree)
  have small := cylinder_marginal D D (fun _ hx => hx) P loc
  have large := cylinder_marginal D E Finset.subset_union_left P loc
  refine (small.symm.trans large).le.trans ((Budgets.prob_not_PadGood_le sk E Finset.subset_union_right).trans ?_)
  rw [fr_one_two_pow,← ofReal_half_pow]
  exact ENNReal.ofReal_le_ofReal Budgets.epsPad_lt_pow.le

end
end ShrincsGolfCandidate.M167_2832.SecPadFailure

namespace ShrincsGolfCandidate.M167_2832.SecCircuit

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Scheme Wire SecFrame SecPadFailure PadRows
open ShrincsGolfCandidate.M167_2832.SiteMass
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel (fr fr_le_fr)
open scoped ENNReal

noncomputable section
attribute [local irreducible] PadRows.counters merkleNodeOf joinZ colSite PadTable.blockDraw
namespace HiddenPad

def tweak (t : Nat) (u : Node) : Node := u ^^^ BitVec.ofNat 129 t
def sameResidue (m : Nat) (x y : Node) := y.toNat % m == x.toNat % m

/-- Only these two projections of a reduced word are needed for the raw
permutation argument. No uniformity of the high digit is assumed. -/
private theorem low_word (w : BitVec 256) : (merkleNodeOf w).toNat % 2^120 = w.toNat % 2^120 := by
  exact (frac_red_fields HI_A 120 w _ (merkleNodeOf_toNat w)).1.symm

private theorem high_word (w : BitVec 256) :
    (merkleNodeOf w).toNat / 2^120 = (w.extractLsb' 128 64).toNat % HI_A := by
  rw [toNat_extract]; exact (frac_red_fields HI_A 120 w _ (merkleNodeOf_toNat w)).2.symm

private theorem red_low_bit (w : BitVec 256) (j : Nat) (hj : j < 120) :
    (merkleNodeOf w).getLsbD j = w.getLsbD j := by
  have e := congrArg (fun n : Nat => n.testBit j) (low_word w)
  simpa only [Nat.testBit_mod_two_pow,hj,decide_true,Bool.true_and,BitVec.testBit_toNat] using e

private theorem mask_off (w t j : Nat) (ht : t < PAD_TRIALS) (hj : 120 ≤ j) :
    (BitVec.ofNat w t).getLsbD j = false := by
  have ht' : t < 2^j := ht.trans_le ((by norm_num [PAD_TRIALS] : PAD_TRIALS ≤ 2^120).trans
    (Nat.pow_le_pow_right (by decide) hj))
  rw [BitVec.getLsbD_ofNat,Nat.testBit_lt_two_pow ht',Bool.and_false]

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
    𝒮[PadTable.nodeDraw merkleNodeOf >>= fun u => pure (tweak t u)] = 𝒮[PadTable.nodeDraw merkleNodeOf] := by
  apply PadTable.translate_of_raw_equiv merkleNodeOf _ (rawXor t)
  intro w
  let w' := rawXor t w
  have hi : w'.extractLsb' 128 64 = w.extractLsb' 128 64 := by
    change (w ^^^ BitVec.ofNat 256 t).extractLsb' 128 64 = w.extractLsb' 128 64
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_xor,
      mask_off 256 t (128+j) ht (by omega),Bool.xor_false]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  change ((merkleNodeOf w) ^^^ BitVec.ofNat 129 t).getLsbD j = (merkleNodeOf w').getLsbD j
  rw [BitVec.getLsbD_xor]
  by_cases low : j < 120
  · rw [red_low_bit _ _ low,red_low_bit _ _ low]
    change _ = (w ^^^ BitVec.ofNat 256 t).getLsbD j
    simp only [BitVec.getLsbD_xor,BitVec.getLsbD_ofNat,hj,show j < 256 by omega,decide_true,Bool.true_and]
  · rw [mask_off 129 t j ht (by omega),Bool.xor_false]
    have q : (merkleNodeOf w).toNat / 2^120 = (merkleNodeOf w').toNat / 2^120 := by
      rw [high_word,high_word,hi]
    have bit := congrArg (fun n : Nat => n.testBit (j-120)) q
    simpa only [Nat.testBit_div_two_pow,show 120+(j-120) = j by omega,
      show j-120+120 = j by omega,BitVec.testBit_toNat] using bit

def oldPath (k : TreeKey) (b : PadTable.Block Nat Node (Depth k)) : Fin (Depth k+1) → Node :=
  fun j => (b.2.rev.reverse.head?.map (fun a => nodeAt a.2 j)).getD b.1.pad

def asRecord (k : TreeKey) (b : PadTable.Block Nat Node (Depth k)) : PadRecord k :=
  pack k ⟨b.1.left,oldPath k b,fun j => PadTable.coord (level j) b.1.siblings⟩ b.2

def draws (k : TreeKey) : ProbComp (PadRecord k) :=
  asRecord k <$> PadTable.blockDraw merkleNodeOf (Depth k) tweak (sameResidue (padMod k.1.val))
    (counters PAD_TRIALS 0)

private theorem bind_support {A B : Type} (m : ProbComp A) (f g : A → ProbComp B)
    (eq : ∀ a ∈ support m, 𝒮[f a] = 𝒮[g a]) : 𝒮[m >>= f] = 𝒮[m >>= g] := by
  apply evalSPMF_ext; intro z
  rw [probOutput_bind_eq_tsum,probOutput_bind_eq_tsum]
  apply tsum_congr; intro a
  by_cases ha : a ∈ support m
  · have out : Pr[= z | f a] = Pr[= z | g a] := by
      rw [← probOutput_evalSPMF,eq a ha,probOutput_evalSPMF]
    rw [out]
  · rw [probOutput_eq_zero_of_not_mem_support ha,zero_mul,zero_mul]

private theorem oldest_cons {A : Type} (a : A) (old : List A) {z : A}
    (ho : old.reverse.head? = some z) : (a::old).reverse.head? = some z := by
  rw [List.reverse_cons]
  cases e : old.reverse with
  | nil => rw [e] at ho; cases ho
  | cons b bs => rw [e] at ho; exact ho

private theorem scan_keeps_oldest {d : Nat} (s : PadTable.Sibs Node d) (start' : Nat → Node)
    (test : Node → Bool) (ts : List Nat) (old : List (PadTable.Attempt Nat Node d))
    {z : PadTable.Attempt Nat Node d} (hz : old.reverse.head? = some z) :
    ∀ r ∈ support (PadTable.scan merkleNodeOf s start' test pure ts old),
      r.rev.reverse.head? = some z := by
  induction ts generalizing old with
  | nil =>
    intro r hr
    rw [PadTable.scan_nil,support_pure,Set.mem_singleton_iff] at hr
    subst r; exact hz
  | cons t ts ih =>
    intro r hr
    rw [PadTable.scan_cons,mem_support_bind_iff] at hr
    obtain ⟨p,_,h⟩ := hr
    have before := oldest_cons (t,p) old hz
    split_ifs at h
    · rw [support_pure,Set.mem_singleton_iff] at h; subst r; exact before
    · exact ih _ before r h

private theorem afterZero_oldest {d : Nat} (s : PadTable.Sibs Node d) (start' : Nat → Node)
    (test : Node → Bool) (p : PadTable.Path Node d) (ts : List Nat) (r : PadTable.Record
      (PadTable.Attempt Nat Node d)) (hr : r ∈ support (PadTable.afterZero merkleNodeOf s start' test 0 p ts)) :
    r.rev.reverse.head? = some (0,p) := by
  rw [PadTable.afterZero] at hr
  split_ifs at hr
  · rw [support_pure,Set.mem_singleton_iff] at hr; subst r; exact Eq.refl _
  · exact scan_keeps_oldest s start' test ts [(0,p)] rfl r hr

def tapeOf (k : TreeKey) (v : PadTable.Chain (BitVec 256) Unit (Depth k)) : Tape k :=
  fun j => PadTable.coord (level j) v

def fromBoundary (k : TreeKey) (b : PadTable.Inputs Node (Depth k))
    (v : PadTable.Chain (BitVec 256) Unit (Depth k)) : PadInputs k.1.val :=
  ⟨b.left,nodeAt (PadTable.fromTape merkleNodeOf b.siblings v (tweak 0 b.pad)),
    fun j => PadTable.coord (level j) b.siblings⟩

private theorem tabulate_tape {F : Type} {d : Nat} (v : PadTable.Chain F Unit d) :
    PadTable.tabulate d (fun e => PadTable.coord (level (offset e)) v) = v := by
  simp only [level_offset,PadTable.tabulate_coord]

private theorem boundary_start (k : TreeKey) (b : PadTable.Inputs Node (Depth k))
    (v : PadTable.Chain (BitVec 256) Unit (Depth k)) :
    start (fromBoundary k b v) = fun t => tweak t b.pad := by
  funext t
  change tweak t (nodeAt (PadTable.fromTape merkleNodeOf b.siblings v (tweak 0 b.pad)) 0) = tweak t b.pad
  have zero (u : Node) : tweak 0 u = u := by simp [tweak]
  exact congrArg (tweak t) ((nodeAt_tape_start (Depth k) b.siblings v (tweak 0 b.pad)).trans (zero b.pad))

private theorem boundary_zero (k : TreeKey) (b : PadTable.Inputs Node (Depth k))
    (v : PadTable.Chain (BitVec 256) Unit (Depth k)) :
    zeroPath (k := k) (fromBoundary k b v) (tapeOf k v) =
      PadTable.fromTape merkleNodeOf b.siblings v (tweak 0 b.pad) := by
  have ss : sibs (k := k) (fromBoundary k b v) = b.siblings := tabulate_tape b.siblings
  unfold zeroPath
  rw [ss,boundary_start]
  exact congrArg (fun bits => PadTable.fromTape merkleNodeOf b.siblings bits (tweak 0 b.pad)) (tabulate_tape v)

private theorem preload_tail {A : Type} (k : TreeKey) (b : PadTable.Inputs Node (Depth k))
    (v : PadTable.Chain (BitVec 256) Unit (Depth k)) (ts : List Nat) (K : PadRecord k → ProbComp A) :
    let i := fromBoundary k b v
    let p := PadTable.fromTape merkleNodeOf b.siblings v (tweak 0 b.pad)
    𝒮[PadTable.afterZero merkleNodeOf b.siblings (fun t => tweak t b.pad)
        (sameResidue (padMod k.1.val) b.left) 0 p ts >>= fun r => K (asRecord k (b,r))] =
    𝒮[PadTable.afterZero merkleNodeOf (sibs (k := k) i) (start i) (hit i) 0
        (zeroPath (k := k) i (tapeOf k v)) ts >>= fun r => K (pack k i r)] := by
  dsimp only
  have ss : sibs (k := k) (fromBoundary k b v) = b.siblings := tabulate_tape b.siblings
  have ok : hit (fromBoundary k b v) = sameResidue (padMod k.1.val) b.left := rfl
  rw [ss,boundary_start,ok,boundary_zero]
  apply bind_support
  intro r hr
  let p := PadTable.fromTape merkleNodeOf b.siblings v (tweak 0 b.pad)
  have hz := afterZero_oldest b.siblings (fun t => tweak t b.pad)
    (sameResidue (padMod k.1.val) b.left) p ts r hr
  have pathEq : oldPath k (b,r) = nodeAt p := by
    funext j
    change (r.rev.reverse.head?.map (fun a => nodeAt a.2 j)).getD b.pad = nodeAt p j
    rw [hz] <;> rfl
  have same : asRecord k (b,r) = pack k (fromBoundary k b v) r := by
    exact congrArg (fun path => pack k ⟨b.left,path,fun j => PadTable.coord (level j) b.siblings⟩ r) pathEq
  rw [same]

/-- The marginal used by both hidden-input estimates. Boundary words can be
grouped with their ordinary raw producers; the first trial uses that very
tape in sampleRecord. No unseen suffix is returned to the caller. -/
theorem draws_preloaded_law {A : Type} (k : TreeKey) (K : PadRecord k → ProbComp A) :
    𝒮[draws k >>= K] =
    𝒮[PadTable.boundaries merkleNodeOf (Depth k) >>= fun b =>
      PadTable.stackDraw PadTable.wordDraw (Depth k) >>= fun v =>
        sampleRecord (k := k) (fromBoundary k b v) (tapeOf k v) >>= K] := by
  simp only [draws,SecPadFailure.trial_counters_cons,PadTable.blockDraw,bind_map_left,bind_assoc,pure_bind,Function.comp_def]
  apply evalSPMF_bind_congr' _; intro b
  let ts := counters (PAD_TRIALS-1) 1
  refine (PadTable.zero_then_scan_law merkleNodeOf b.siblings (fun t => tweak t b.pad)
    (sameResidue (padMod k.1.val) b.left) 0 ts (fun r => K (asRecord k (b,r)))).trans ?_
  apply evalSPMF_bind_congr' _; intro v
  simpa only [sampleRecord,kernel,bind_map_left,Function.comp_def] using preload_tail k b v ts K

private theorem lookup_present (q : Node × Node) (rows : List (PadTable.Cell Node))
    (key : ∃ u ∈ rows, u.1 = q) : (PadTable.lookup q rows).isSome = true := by
  induction rows with
  | nil => obtain ⟨_,hm,_⟩ := key; exact (List.not_mem_nil hm).elim
  | cons u us ih =>
    by_cases e : q = u.1
    · rw [PadTable.lookup,if_pos e] <;> rfl
    · rw [PadTable.lookup,if_neg e]
      obtain ⟨v,hv,eq⟩ := key
      have ne : v ≠ u := fun he => e (eq.symm.trans (congrArg Prod.fst he))
      exact ih ⟨v,(List.mem_cons.mp hv).resolve_left ne,eq⟩

private theorem present {d : Nat} (j : PadTable.Level d) (s z : Node) (r : PadTable.Record
    (PadTable.Attempt Nat Node d)) (a : PadTable.Attempt Nat Node d) (ha : a ∈ r.rev)
    (he : (PadTable.coord j a.2).1 = (s,z)) : (PadTable.recordReplay r j (s,z)).isSome = true := by
  let cell : PadTable.Attempt Nat Node d → PadTable.Cell Node :=
    fun u => PadTable.coord (A := PadTable.Cell Node) (Z := Node) j u.2
  have hm : cell a ∈ r.rev.map cell := List.mem_map.mpr ⟨a,ha,rfl⟩
  change (PadTable.lookup (s,z) (r.rev.map cell)).isSome = true
  exact lookup_present (s,z) (r.rev.map cell) ⟨cell a,hm,he⟩

private theorem selected_pair (k : TreeKey) (b : PadTable.Block Nat Node (Depth k))
    (hne : b.2.rev ≠ []) :
    PadTable.selectedPair b = some ((asRecord k b).inputs.left,
        (asRecord k b).selectedOrZero.path (Fin.last (Depth k))) := by
  cases hw : b.2.winner with
  | some w =>
    simp only [asRecord,pack,PadRecord.selectedOrZero,PadRecord.spine?,PadTable.selectedPair,
      PadTable.selectedTrial,result,hw,spine,Option.map_some,Option.getD_some,nodeAt_last]
  | none =>
    cases he : b.2.rev.reverse with
    | nil => exact (hne (by simpa using congrArg List.reverse he)).elim
    | cons a rest =>
      simp only [asRecord,pack,PadRecord.selectedOrZero,PadRecord.spine?,PadRecord.zeroSpine,
        PadTable.selectedPair,PadTable.selectedTrial,result,hw,oldPath,he,List.head?_cons,
        Option.map_some,Option.getD_some,Option.getD_none,nodeAt_last]

-- Only one step of scan is exposed. On a miss, induction on the *variable*
-- remaining list already proved that the oldest retained attempt survives.
private theorem nonempty_block_cons (d : Nat) (tw : Nat → Node → Node) (test : Node → Node → Bool)
    (t : Nat) (ts : List Nat) (b : PadTable.Block Nat Node d)
    (hb : b ∈ support (PadTable.blockDraw merkleNodeOf d tw test (t::ts))) : b.2.rev ≠ [] := by
  rw [PadTable.blockDraw,mem_support_bind_iff] at hb
  obtain ⟨i,_,hb⟩ := hb
  rw [mem_support_bind_iff] at hb
  obtain ⟨r,hr,hb⟩ := hb
  rw [support_pure,Set.mem_singleton_iff] at hb
  subst b
  rw [PadTable.scan_cons,mem_support_bind_iff] at hr
  obtain ⟨p,_,hr⟩ := hr
  by_cases hit : test i.left (PadTable.lastWord (N := Node) (c := d) p) = true
  · rw [if_pos hit,support_pure,Set.mem_singleton_iff] at hr
    subst r
    exact List.cons_ne_nil _ _
  · rw [if_neg hit] at hr
    have kept := scan_keeps_oldest (d := d) i.siblings (fun u => tw u i.pad) (test i.left) ts
      [(t,p)] (z := (t,p)) rfl r hr
    intro empty
    change r.rev = [] at empty
    rw [empty] at kept
    cases kept

private theorem supported_nonempty (k : TreeKey) {b : PadTable.Block Nat Node (Depth k)}
    (hb : b ∈ support (PadTable.blockDraw merkleNodeOf (Depth k) tweak (sameResidue (padMod k.1.val))
      (counters PAD_TRIALS 0))) : b.2.rev ≠ [] := by
  rw [SecPadFailure.trial_counters_cons] at hb
  exact nonempty_block_cons _ _ _ _ _ b hb

theorem byte_uniform (u : Fin 256) :
    Pr[fun x : Node => x.toNat % 256 = u.val | PadTable.nodeDraw merkleNodeOf] = fr 1 256 := by
  apply le_antisymm
  · rw [PadTable.nodeDraw,bind_pure_comp,probEvent_map]
    apply probEvent_uniform_lowBits_le 8 248 rfl u.val _
    intro x hx
    have hl := congrArg (fun n : Nat => n % 256) (low_word x)
    simp only [Nat.mod_mod_of_dvd _ (show 256 ∣ 2^120 from ⟨2^112, by norm_num⟩)] at hl
    exact hl.symm.trans hx
  · have h := SecPadFailure.residue_floor 256 (by decide) u.val u.isLt
    refine le_trans ?_ h
    unfold residueFloor
    apply fr_le_fr <;> norm_num

end HiddenPad

-- Prove the event inclusion on an arbitrary history and inputs, before
-- substituting the sampled block or its stream of scheduled counters.
private theorem pack_present {k : TreeKey} (i : PadInputs k.1.val) (r : History k)
    (j : Col k) (s z : Node) (hq : (recordReplay (pack k i r) (joinZ k j s z)).isSome = true) :
    (PadTable.recordReplay r (level j) (s,z)).isSome = true := by
  cases eq : recordReplay (pack k i r) (joinZ k j s z) with
  | none => rw [eq] at hq; cases hq
  | some v =>
    obtain ⟨a,ha,he,_⟩ := replayRows_source (k := k) (rows := (pack k i r).rows) eq
    obtain ⟨u,hu,j',rfl⟩ := mem_pack (k := k) (i := i) (r := r) ha
    rw [row_key] at he
    obtain ⟨same,hl,hr⟩ := joinZ_eq_iff.mp he
    have eqj := colSite_injective k same
    subst j'
    exact HiddenPad.present _ _ _ r u hu (Prod.ext hl.symm hr.symm)

/-- A fixed, valid *physical* address in one unopened lower block. -/
theorem HiddenPad.hidden_input_hit_le (b : TreeKeyZ) (j : Col b.val) (s z : Node) :
    Pr[fun r => (recordReplay r (joinZ b.val j s z)).isSome = true | HiddenPad.draws b.val] ≤
      (PAD_TRIALS : ℝ≥0∞) * padPointMass^2 := by
  let k := b.val
  rw [HiddenPad.draws,probEvent_map]
  refine (probEvent_mono ?_).trans (PadTable.hidden_input_hit_le merkleNodeOf (level j) HiddenPad.tweak
    (HiddenPad.sameResidue (padMod k.1.val)) (counters PAD_TRIALS 0) PAD_TRIALS (counters_length _ _).le
    padPointMass atom_le (fun t ht => HiddenPad.translate t (by
      simpa only [Nat.zero_add] using (mem_counters.mp ht).2)) s z)
  intro B _ hq
  exact pack_present (k := k) ⟨B.1.left,HiddenPad.oldPath k B,fun c => PadTable.coord (level c) B.1.siblings⟩
    B.2 j s z hq

private theorem selected_event_le (k : TreeKey) (s z : Node) :
    Pr[fun r => (r.inputs.left,r.selectedOrZero.path (Fin.last (Depth k))) = (s,z) | HiddenPad.draws k] ≤
      Pr[fun B => PadTable.selectedPair B = some (s,z) | PadTable.blockDraw merkleNodeOf (Depth k)
        HiddenPad.tweak (HiddenPad.sameResidue (padMod k.1.val)) (counters PAD_TRIALS 0)] := by
  rw [HiddenPad.draws,probEvent_map]
  apply probEvent_mono
  intro B hB eq
  exact (HiddenPad.selected_pair k B (HiddenPad.supported_nonempty k hB)).trans (congrArg some eq)

/-- SPEC §9 alternative. The ordinary zero pair on exhaustion is already
in the same union. PadTable.fallback_site_charges_fr prices both uses. -/
theorem hidden_pair_hit_le_union (b : TreeKeyZ) (s z : Node) :
    Pr[fun r => (r.inputs.left,r.selectedOrZero.path (Fin.last (Depth b.val))) = (s,z) |
      HiddenPad.draws b.val] ≤ (PAD_TRIALS : ℝ≥0∞) * padPointMass^2 := by
  refine (selected_event_le b.val s z).trans ?_
  rw [SecPadFailure.trial_counters_cons]
  have len : (0 :: counters (PAD_TRIALS-1) 1).length ≤ PAD_TRIALS :=
    ((congrArg List.length SecPadFailure.trial_counters_cons.symm).trans (counters_length _ _)).le
  have valid (t : Nat) (ht : t ∈ 0 :: counters (PAD_TRIALS-1) 1) : t < PAD_TRIALS := by
    rw [← SecPadFailure.trial_counters_cons] at ht
    simpa only [Nat.zero_add] using (mem_counters.mp ht).2
  exact PadTable.hidden_pair_hit_le merkleNodeOf _ HiddenPad.tweak (HiddenPad.sameResidue _)
    0 _ PAD_TRIALS len padPointMass atom_le (fun t ht => HiddenPad.translate t (valid t ht)) s z

private theorem byte_bound_at (d m : Nat) (hd : d = 4) (hm : m = 256)
    (ts : List Nat) (s z : Node) :
    Pr[fun B => PadTable.selectedPair B = some (s,z) |
      PadTable.blockDraw merkleNodeOf d HiddenPad.tweak (HiddenPad.sameResidue m) (0::ts)] ≤
      256 * padPointMass^2 := by
  subst d; subst m
  exact PadTable.hidden_byte_pair_hit_le merkleNodeOf 3 HiddenPad.tweak (fun x : Node => x.toNat % 256)
    (fun x => Nat.mod_lt _ (by decide)) 0 ts padPointMass atom_le HiddenPad.byte_uniform s z

/-- The matching-byte predicate and the zero fallback matter here. The
tweak-union bound for an arbitrary predicate has a different constant. -/
theorem HiddenPad.hidden_pair_hit_le (b : TreeKeyZ) (s z : Node) :
    Pr[fun r => (r.inputs.left,r.selectedOrZero.path (Fin.last (Depth b.val))) = (s,z) |
      HiddenPad.draws b.val] ≤ 256 * padPointMass^2 := by
  refine (selected_event_le b.val s z).trans ?_
  rw [SecPadFailure.trial_counters_cons]
  exact byte_bound_at _ _ (TreeKeyZ.shape b).1 (TreeKeyZ.shape b).2 _ s z

end
end ShrincsGolfCandidate.M167_2832.SecCircuit
