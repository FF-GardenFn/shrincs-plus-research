import ShrincsGolfCandidate.M167_2832.SecCircuit
import ShrincsGolfCandidate.M167_2832.SecFrame
import ShrincsGolfCandidate.M167_2832.SecTransfer

/-!
# `M167_2832` Sampling Primitives, Search-Prefix Overlay, and `H_wots` Patching Laws (`SecPatch.lean`)

Zero dependency on `Bgs4.Scheme`. Self-contained port of `WotsPatch2899` (§1–2) and
`BlindGame2899/Patch.lean` (§4a–4b) onto `M167_2832`'s 144-bit `C = 1` unranked WOTS+C decoder
(`K_HIT_144 = 123,361`, `N_HTX`, `unrankWotsEquiv`, `decodeHWotsTargetEquiv`, `carryShift`):
1. `sampleVec`, `patchAt`, `patchAt_law`, `reencode_single_law`, `sampleVec_map_equiv`.
2. `ValidWots`, `sampleValidWots`, `decodeHWots0`, `decodeValidWots`, `reencodeWots`,
   `wotsAcceptEquiv`, `patchWots_law`.
3. `sampleFn`, `sampleFn_erase`, `sampleFn_update_absorb`, `uniform_combinePrfAns`,
   `uniform_combinePrfAns_lo`, `tableDraw_update_absorb`, `tableDraw_update_lo_absorb`.
4. `firstSome`, `inSearchPrefix`, `eval_searchLoop_eq_firstSome`, `overlaySearchAux`,
   `overlaySearchAux_apply_eq`, `overlaySearch_law`, `vecPrefix`/`vecPatch`/`vecMerge`,
   `M_WOTS`, `htSearchCap`, `patchWotsPrefix`, `patchWotsPrefix_law`.
-/

namespace ShrincsGolfCandidate.M167_2832.SecPatch

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.SecCircuit
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.Budgets (tableSampler tableDraw card_bitVec_any)
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-! ### 1. Generic Sampling Primitives and Search-Target Patching Law -/

/-- Upper bound across all four HT layer counter limits (independent of the circuit tape cap; the top uses 2,721,772). -/
def M_WOTS : Nat := 3342171

theorem M_WOTS_le_pow24 : M_WOTS ≤ 2 ^ 24 := sorry

theorem htMaxCtr_le_M_WOTS (l : Nat) : htMaxCtr l ≤ M_WOTS := sorry

/-- Capped per-layer WOTS search budget (symbolic in `mWots`). -/
def htSearchCap (mWots l : Nat) : Nat := min mWots (htMaxCtr l)

theorem htSearchCap_le (mWots l : Nat) : htSearchCap mWots l ≤ mWots := sorry

theorem htSearchCap_M_WOTS (l : Nat) : htSearchCap M_WOTS l = htMaxCtr l := sorry

/-- Sample `M` independent uniform 256-bit answers recursively (symbolic in `M`). -/
def sampleVec : (M : Nat) → ProbComp (Fin M → BitVec 256)
  | 0 => pure Fin.elim0
  | M + 1 => do
      let y ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
      let tail ← sampleVec M
      return Fin.cons y tail

@[simp] theorem probFailure_sampleVec : ∀ M, Pr[⊥ | sampleVec M] = 0
  | 0 => by simp [sampleVec]
  | M + 1 => by simp [sampleVec]

theorem evalSPMF_bind_left {α β : Type} {m1 m2 : ProbComp α}
    (h : 𝒮[m1] = 𝒮[m2]) (k : α → ProbComp β) :
    𝒮[m1 >>= k] = 𝒮[m2 >>= k] := sorry

theorem uniform_map_equiv (e : BitVec 256 ≃ BitVec 256) :
    𝒮[e <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
    𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] := sorry

theorem sampleVec_map_equiv (e : BitVec 256 ≃ BitVec 256) :
    ∀ M : Nat,
      𝒮[(fun v c => e (v c)) <$> sampleVec M] = 𝒮[sampleVec M] := sorry

theorem evalSPMF_bind_const_of_probFailure_zero {α β : Type}
    (m : ProbComp α) (hm : Pr[⊥ | m] = 0) (k : ProbComp β) :
    𝒮[m >>= fun _ => k] = 𝒮[k] := sorry

theorem tsum_probOutput_of_probFailure_zero {α : Type}
    (m : ProbComp α) (hm : Pr[⊥ | m] = 0) :
    ∑' a : α, Pr[= a | m] = 1 := sorry

/-- Replace the first decoding entry of `raw : Fin M → BitVec 256` with `reencode (raw c0) b`. -/
def patchAt {β : Type} (dec : BitVec 256 → Option β) (reencode : BitVec 256 → β → BitVec 256) :
    (M : Nat) → (Fin M → BitVec 256) → β → (Fin M → BitVec 256)
  | 0, raw, _ => raw
  | M + 1, raw, b =>
      match dec (raw 0) with
      | some _ => Fin.cons (reencode (raw 0) b) (fun i => raw i.succ)
      | none => Fin.cons (raw 0) (patchAt dec reencode M (fun i => raw i.succ) b)

theorem patchAt_law {β : Type} (dec : BitVec 256 → Option β)
    (reencode : BitVec 256 → β → BitVec 256) (sampleB : ProbComp β)
    (hsamp : Pr[⊥ | sampleB] = 0)
    (hsingle : 𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => sampleB >>= fun b =>
      pure (match dec y with | none => y | some _ => reencode y b)] =
      𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))]) :
    ∀ M : Nat,
      𝒮[sampleVec M >>= fun raw => sampleB >>= fun b => pure (patchAt dec reencode M raw b)] =
        𝒮[sampleVec M] := sorry

theorem reencode_single_law {B F : Type} [DecidableEq F] (dec : BitVec 256 → Option B)
    (reencode : BitVec 256 → B → BitVec 256) (sampleB : ProbComp B) (hsamp : Pr[⊥ | sampleB] = 0)
    (pB : ENNReal) (hpB : ∀ b, Pr[= b | sampleB] = pB)
    (e : {a : BitVec 256 // (dec a).isSome = true} ≃ B × F)
    (he1 : ∀ a, dec a.1 = some (e a).1)
    (hre : ∀ (y : BitVec 256) (hy : (dec y).isSome = true) (b : B),
      reencode y b = (e.symm (b, (e ⟨y, hy⟩).2)).1) :
    𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => sampleB >>= fun b =>
      pure (match dec y with | none => y | some _ => reencode y b)] =
      𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] := sorry

/-! ### 2. `M167_2832` 144-Bit `C = 1` Unranked `H_wots` Patching Law (`K_HIT_144 = 123,361`) -/

abbrev ValidWots (l : Nat) := { v : WotsDigits // wotsValidX l v }

def decodeHWots0 (l : Nat) (ans : BitVec 256) : Option WotsDigits :=
  decodeHWotsTarget l 0 ans

theorem decodeHWots0_some_iff (l : Nat) (ans : BitVec 256) (v : WotsDigits) :
    decodeHWots0 l ans = some v ↔
      wotsValidX l v ∧
        hWotsX144 ans < K_HIT_144 * htCarryT l * N_HTX l ∧
        hWotsX144 ans % N_HTX l = rankWots l v ∧
        (hWotsX144 ans / N_HTX l) % htCarryT l = 0 := sorry

theorem decodeHWots0_validX {l : Nat} {ans : BitVec 256} {v : WotsDigits}
    (h : decodeHWots0 l ans = some v) : wotsValidX l v := sorry

theorem decodeHWotsTarget_carryShift (l c : Nat) (hc : c < htCarryT l) (y : BitVec 256) :
    decodeHWotsTarget l c (carryShift l c y) = decodeHWots0 l y := sorry

theorem decodeHWotsTarget_eq_decodeHWots0_symm (l c : Nat) (hc : c < htCarryT l) (y : BitVec 256) :
    decodeHWotsTarget l c y = decodeHWots0 l ((carryShift l c).symm y) := sorry

noncomputable def validWotsEquiv (l : Nat) : ValidWots l ≃ Fin ((N_HTX l - 1) + 1) :=
  (unrankWotsEquiv l).symm.trans (finCongr (Nat.sub_add_cancel (nHtx_pos l)).symm)

noncomputable def sampleValidWots (l : Nat) : ProbComp (ValidWots l) :=
  (validWotsEquiv l).symm <$> ($ᵗ Fin ((N_HTX l - 1) + 1) : ProbComp (Fin ((N_HTX l - 1) + 1)))

@[simp] theorem probFailure_sampleValidWots (l : Nat) : Pr[⊥ | sampleValidWots l] = 0 := sorry

theorem probOutput_sampleValidWots (l : Nat) (v : ValidWots l) :
    Pr[= v | sampleValidWots l] = (N_HTX l : ENNReal)⁻¹ := sorry

def decodeValidWots (l : Nat) (y : BitVec 256) : Option (ValidWots l) :=
  match h : decodeHWots0 l y with
  | none => none
  | some w => some ⟨w, decodeHWots0_validX h⟩

theorem decodeValidWots_eq_none_iff (l : Nat) (y : BitVec 256) :
    decodeValidWots l y = none ↔ decodeHWots0 l y = none := sorry

theorem decodeValidWots_eq_some_iff (l : Nat) (y : BitVec 256) (v : ValidWots l) :
    decodeValidWots l y = some v ↔ decodeHWots0 l y = some v.1 := sorry

theorem decodeValidWots_isSome_iff (l : Nat) (y : BitVec 256) :
    (decodeValidWots l y).isSome = (decodeHWots0 l y).isSome := sorry

def reencodeWots (l : Nat) (y : BitVec 256) (v : ValidWots l) : BitVec 256 :=
  hwBuild144 (y.extractLsb' 144 112)
    (rankWots l v.1 + (htCarryT l * ((hWotsX144 y / N_HTX l) / htCarryT l)) * N_HTX l)

/-- Exact fiber equivalence on accepted carry-`0` `H_wots` answers (`ValidWots l × (Fin K_HIT_144 × BitVec 112)`). -/
noncomputable def wotsAcceptEquiv (l : Nat) :
    {a : BitVec 256 // (decodeValidWots l a).isSome = true} ≃
      ValidWots l × (Fin K_HIT_144 × BitVec 112) :=
  (Equiv.subtypeEquivRight (fun a => by rw [decodeValidWots_isSome_iff]; rfl)).trans
    ((decodeHWotsTargetEquiv l 0 (htCarryT_pos l)).trans
      ((unrankWotsEquiv l).prodCongr (Equiv.refl _)))

private theorem wotsAcceptEquiv_fst (l : Nat) (a : {a : BitVec 256 // (decodeValidWots l a).isSome = true}) :
    decodeValidWots l a.1 = some (wotsAcceptEquiv l a).1 := sorry

private theorem reencodeWots_eq_symm (l : Nat) (y : BitVec 256) (hy : (decodeValidWots l y).isSome = true)
    (v : ValidWots l) :
    reencodeWots l y v = ((wotsAcceptEquiv l).symm (v, (wotsAcceptEquiv l ⟨y, hy⟩).2)).1 := sorry

theorem decodeValidWots_reencodeWots (l : Nat) (y : BitVec 256) (v v0 : ValidWots l)
    (hy : decodeValidWots l y = some v0) :
    decodeValidWots l (reencodeWots l y v) = some v := sorry

theorem patchWots_law (l M : Nat) :
    𝒮[sampleVec M >>= fun raw => sampleValidWots l >>= fun v =>
      pure (patchAt (decodeValidWots l) (reencodeWots l) M raw v)] =
    𝒮[sampleVec M] := sorry

/-! ### 3. `sampleFn`, `combinePrfAns` Uniformity, and `tableDraw` Absorption -/

def sampleFn {α β : Type} [DecidableEq α] (L : List α) (dflt : β) (m : ProbComp β) :
    ProbComp (α → β) :=
  match L with
  | [] => pure (fun _ => dflt)
  | a :: rest => do
      let v ← m
      let f ← sampleFn rest dflt m
      return Function.update f a v

theorem probFailure_sampleFn {α β : Type} [DecidableEq α] (L : List α) (dflt : β) (m : ProbComp β) :
    Pr[⊥ | sampleFn L dflt m] = 0 := sorry

theorem sampleFn_erase {α β : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup) (dflt : β)
    (m : ProbComp β) (a : α) (ha : a ∈ L) :
    𝒮[sampleFn L dflt m] =
      𝒮[m >>= fun v => sampleFn (L.erase a) dflt m >>= fun f => pure (Function.update f a v)] := sorry

theorem sampleFn_update_absorb {α β γ : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (dflt : β) (m : ProbComp β) (hm : Pr[⊥ | m] = 0) (a : α) (ha : a ∈ L)
    (k : (α → β) → ProbComp γ) :
    𝒮[m >>= fun v => sampleFn L dflt m >>= fun f => k (Function.update f a v)] =
      𝒮[sampleFn L dflt m >>= k] := sorry

theorem uniform_combinePrfAns :
    𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
        ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun hi => pure (combinePrfAns lo hi)] =
      𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] := sorry

theorem uniform_combinePrfAns_lo :
    𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
        pure (combinePrfAns lo (y.extractLsb' 128 128))] =
      𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] := sorry

theorem tableDraw_update_absorb {α : Type} (D : Finset Query) (q : Query) (hq : q ∈ D)
    (k : (D → BitVec 256) → ProbComp α) :
    𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v => tableDraw D >>= fun g =>
      k (Function.update g ⟨q, hq⟩ v)] =
      𝒮[tableDraw D >>= k] := sorry

/-- Complete a selected part of a stopped cache on the finite observation
domain. Other coordinates always come from the independent table. -/
noncomputable def completeRows (D : Finset Query) (use : Query → Prop)
    (c : QueryCache HashSpec) (g : D → BitVec 256) (x : D) : BitVec 256 := by
  classical exact if use x.val then (c x.val).getD (g x) else g x

/-- Reading adaptively, retaining the cache, then drawing its missing entries
has exactly the initial completed-table law. The result of the program is
forgotten here but its complete keys, including aliases, are retained. There
is no footprint condition: a draw outside the observed set integrates to one. -/
theorem completeRows_run_law {α β : Type} (D : Finset Query) (use : Query → Prop)
    (p : OracleComp HashSpec α) (c : QueryCache HashSpec) (k : (D → BitVec 256) → ProbComp β) :
    𝒮[Budgets.roRun p c >>= fun z => tableDraw D >>= fun g => k (completeRows D use z.2 g)] =
      𝒮[tableDraw D >>= fun g => k (completeRows D use c g)] := sorry

theorem tableDraw_update_lo_absorb {α : Type} (D : Finset Query) (q : Query) (hq : q ∈ D)
    (k : (D → BitVec 256) → ProbComp α) :
    𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo => tableDraw D >>= fun g =>
      k (Function.update g ⟨q, hq⟩ (combinePrfAns lo ((g ⟨q, hq⟩).extractLsb' 128 128)))] =
      𝒮[tableDraw D >>= k] := sorry

/-! ### 4. Search-Prefix Overlay, Prefix Splitting, and `patchWotsPrefix_law` -/

def firstSome {β : Type} (dec : BitVec 256 → Option β) :
    (M : Nat) → (Fin M → BitVec 256) → Option (Nat × β)
  | 0, _ => none
  | M + 1, raw =>
      match dec (raw 0) with
      | some b => some (0, b)
      | none => (fun p => (p.1 + 1, p.2)) <$> firstSome dec M (fun i => raw i.succ)

def inSearchPrefix {β : Type} (dec : BitVec 256 → Option β) (M : Nat)
    (raw : Fin M → BitVec 256) (c : Nat) : Prop :=
  ∃ hc : c < M, ∀ c' (hc' : c' < c), dec (raw ⟨c', lt_trans hc' hc⟩) = none

theorem firstSome_some_spec {β : Type} (dec : BitVec 256 → Option β) :
    ∀ (M : Nat) (raw : Fin M → BitVec 256) (c0 : Nat) (b : β),
      firstSome dec M raw = some (c0, b) →
      ∃ hc0 : c0 < M,
        dec (raw ⟨c0, hc0⟩) = some b ∧
        (∀ c' (hc' : c' < c0), dec (raw ⟨c', lt_trans hc' hc0⟩) = none) ∧
        (∀ c, inSearchPrefix dec M raw c ↔ c ≤ c0) := sorry

theorem firstSome_none_spec {β : Type} (dec : BitVec 256 → Option β) :
    ∀ (M : Nat) (raw : Fin M → BitVec 256),
      firstSome dec M raw = none →
      (∀ c (hc : c < M), dec (raw ⟨c, hc⟩) = none) ∧
      (∀ c, inSearchPrefix dec M raw c ↔ c < M) := sorry

theorem eval_searchLoop_eq_firstSome {β : Type} (h : Hash) (qAt : Nat → Query)
    (dec : BitVec 256 → Option β) :
    ∀ (M start : Nat) (raw : Fin M → BitVec 256),
      (∀ (c : Fin M), inSearchPrefix dec M raw c.val → h (qAt (start + c.val)) = raw c) →
      evalWithAnswerFn h (searchLoop qAt dec M start) =
        (fun p => (start + p.1, p.2)) <$> firstSome dec M raw := sorry

def overlaySearchAux {β : Type} (dec : BitVec 256 → Option β) (qAt : Nat → Query)
    (D : Finset Query) :
    (M start : Nat) → (Fin M → BitVec 256) → (D → BitVec 256) → (D → BitVec 256)
  | 0, _, _, g => g
  | M + 1, start, raw, g =>
      let y := raw 0
      let g' := if h : qAt start ∈ D then Function.update g ⟨qAt start, h⟩ y else g
      match dec y with
      | some _ => g'
      | none => overlaySearchAux dec qAt D M (start + 1) (fun i => raw i.succ) g'

theorem overlaySearchAux_update_comm {β : Type} (dec : BitVec 256 → Option β)
    (qAt : Nat → Query) (D : Finset Query) (q0 : D) (y : BitVec 256) :
    ∀ (M start : Nat) (raw : Fin M → BitVec 256) (g : D → BitVec 256),
      (∀ i : Fin M, qAt (start + i.val) ≠ q0.val) →
      overlaySearchAux dec qAt D M start raw (Function.update g q0 y) =
        Function.update (overlaySearchAux dec qAt D M start raw g) q0 y := sorry

theorem overlaySearchAux_apply_of_not_range {β : Type} (dec : BitVec 256 → Option β)
    (qAt : Nat → Query) (D : Finset Query) :
    ∀ (M start : Nat) (raw : Fin M → BitVec 256) (g : D → BitVec 256) (q : D),
      (∀ i : Fin M, q.val ≠ qAt (start + i.val)) →
      overlaySearchAux dec qAt D M start raw g q = g q := sorry

theorem overlaySearchAux_apply_eq {β : Type} (dec : BitVec 256 → Option β)
    (qAt : Nat → Query) (D : Finset Query) :
    ∀ (M start : Nat) (raw : Fin M → BitVec 256) (g : D → BitVec 256)
      (_hinj : ∀ i j : Fin M, qAt (start + i.val) = qAt (start + j.val) → i = j)
      (q : D),
      overlaySearchAux dec qAt D M start raw g q =
        letI := Classical.propDecidable
        if h : ∃ c : Fin M, inSearchPrefix dec M raw c.val ∧ q.val = qAt (start + c.val) then
          raw (Classical.choose h)
        else g q := sorry

theorem overlaySearch_law {α β : Type} (dec : BitVec 256 → Option β) (qAt : Nat → Query)
    (D : Finset Query) :
    ∀ (M start : Nat)
      (_hinj : ∀ i j : Fin M, qAt (start + i.val) = qAt (start + j.val) → i = j)
      (k : (D → BitVec 256) → ProbComp α),
      𝒮[sampleVec M >>= fun raw => tableDraw D >>= fun g =>
        k (overlaySearchAux dec qAt D M start raw g)] =
      𝒮[tableDraw D >>= k] := sorry

theorem firstSome_patchAt {β : Type} (dec : BitVec 256 → Option β)
    (reencode : BitVec 256 → β → BitVec 256)
    (hre : ∀ y b b0, dec y = some b0 → dec (reencode y b) = some b) :
    ∀ (M : Nat) (raw : Fin M → BitVec 256) (b : β),
      firstSome dec M (patchAt dec reencode M raw b) =
        (fun p => (p.1, b)) <$> firstSome dec M raw := sorry

theorem inSearchPrefix_patchAt_iff {β : Type} (dec : BitVec 256 → Option β)
    (reencode : BitVec 256 → β → BitVec 256)
    (hre : ∀ y b b0, dec y = some b0 → dec (reencode y b) = some b)
    (M : Nat) (raw : Fin M → BitVec 256) (b : β) (c : Nat) :
    inSearchPrefix dec M (patchAt dec reencode M raw b) c ↔ inSearchPrefix dec M raw c := sorry

def vecPrefix {M : Nat} (k : Nat) (hk : k ≤ M) (raw : Fin M → BitVec 256) : Fin k → BitVec 256 :=
  fun i => raw ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

def vecPatch {M : Nat} (k : Nat) (_hk : k ≤ M) (raw : Fin M → BitVec 256)
    (p : Fin k → BitVec 256) : Fin M → BitVec 256 :=
  fun i => if hi : i.val < k then p ⟨i.val, hi⟩ else raw i

def vecMerge {M : Nat} (k : Nat) (hk : k ≤ M) (a : Fin k → BitVec 256)
    (b : Fin (M - k) → BitVec 256) : Fin M → BitVec 256 :=
  fun i => if hi : i.val < k then a ⟨i.val, hi⟩ else b ⟨i.val - k, by omega⟩

@[simp] theorem vecPrefix_vecPatch {M : Nat} (k : Nat) (hk : k ≤ M)
    (raw : Fin M → BitVec 256) (p : Fin k → BitVec 256) :
    vecPrefix k hk (vecPatch k hk raw p) = p := sorry

@[simp] theorem vecPrefix_vecMerge {M : Nat} (k : Nat) (hk : k ≤ M)
    (a : Fin k → BitVec 256) (b : Fin (M - k) → BitVec 256) :
    vecPrefix k hk (vecMerge k hk a b) = a := sorry

@[simp] theorem vecPatch_vecMerge {M : Nat} (k : Nat) (hk : k ≤ M)
    (a p : Fin k → BitVec 256) (b : Fin (M - k) → BitVec 256) :
    vecPatch k hk (vecMerge k hk a b) p = vecMerge k hk p b := sorry

theorem sampleVec_cast {n m : Nat} (h : n = m) :
    𝒮[sampleVec n] = 𝒮[sampleVec m >>= fun b => pure (fun r => b (Fin.cast h r))] := sorry

theorem sampleVec_split_merge : ∀ (k M : Nat) (hk : k ≤ M),
    𝒮[sampleVec k >>= fun a => sampleVec (M - k) >>= fun b => pure (vecMerge k hk a b)] =
      𝒮[sampleVec M] := sorry

theorem sampleVec_prefix_map {α : Type} {M : Nat} (k : Nat) (hk : k ≤ M)
    (f : (Fin k → BitVec 256) → ProbComp α) :
    𝒮[sampleVec M >>= fun raw => f (vecPrefix k hk raw)] = 𝒮[sampleVec k >>= f] := sorry

def patchWotsPrefix (w : WotsLeaf) (mWots : Nat) (raw : Fin mWots → BitVec 256)
    (tgt : ValidWots w.l.val) : Fin mWots → BitVec 256 :=
  vecPatch (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw
    (patchAt (decodeValidWots w.l.val) (reencodeWots w.l.val) (htSearchCap mWots w.l.val)
      (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw) tgt)

theorem patchWotsPrefix_law (w : WotsLeaf) (mWots : Nat) :
    𝒮[sampleVec mWots >>= fun raw => sampleValidWots w.l.val >>= fun v =>
      pure (patchWotsPrefix w mWots raw v)] =
    𝒮[sampleVec mWots] := sorry

end ShrincsGolfCandidate.M167_2832.SecPatch
