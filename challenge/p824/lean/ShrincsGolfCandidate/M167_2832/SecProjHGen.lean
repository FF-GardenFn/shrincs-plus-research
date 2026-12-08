-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.SecDetachedC
import ShrincsGolfCandidate.M167_2832.SecR97EagerInv
import ShrincsGolfCandidate.M167_2832.SiteMass

/-!
# `M167_2832` `(H)` Projection Foundation: Generic Samplers, `G97`, and `Pfam` (`SecProjHGen.lean`)

Zero dependency on `Bgs4.Scheme`. Combines:
1. Key-dependent iid tables (`sampleFnD`, `sampleFnD_absorb`), generic eager oracle replacement
   (`HashAbsorbs`, `shared_eager_abs`), and fiber splitting (`unifFiber`, `unif_fiber_split`).
2. `G97 = ZMod (2^96)` ↔ `RVal = BitVec 96` bijection (`toR`, `ofR`, `lineG`, `r0Dist`, `r0_scheme_law`).
3. Per-key path-rejection family `Pfam ω`, split hash sampler `SH` (`hashAbsorbs_SH`), and R97
   table sampler `SR` (`absorbs_SR`).
-/

namespace ShrincsGolfCandidate.M167_2832.SecProjH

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
open ShrincsGolfCandidate.M167_2832.SecPatch
open ShrincsGolfCandidate.M167_2832.SecOverlay
open ShrincsGolfCandidate.M167_2832.SecSignSecrets
open ShrincsGolfCandidate.M167_2832.SecDetached
open ShrincsGolfCandidate.M167_2832.SecR97Eager
open ShrincsGolfCandidate.M167_2832.SiteMass
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm)
open scoped ENNReal

set_option maxHeartbeats 1000000
attribute [local irreducible] SecCircuit.topTrialsM Scheme.searchL3NonzeroM
set_option maxRecDepth 65536
set_option linter.constructorNameAsVariable false
attribute [local irreducible] footprint tableDraw extend M_WOTS

/-! ### 1. Key-dependent iid tables (`sampleFnD`) -/

def sampleFnD {α β : Type} [DecidableEq α] (L : List α) (dflt : β) (m : α → ProbComp β) : ProbComp (α → β) :=
  match L with
  | [] => pure (fun _ => dflt)
  | a :: rest => do
      let v ← m a
      let f ← sampleFnD rest dflt m
      return Function.update f a v

theorem sampleFnD_erase {α β : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup) (dflt : β)
    (m : α → ProbComp β) (a : α) (ha : a ∈ L) :
    𝒮[sampleFnD L dflt m] =
      𝒮[m a >>= fun v => sampleFnD (L.erase a) dflt m >>= fun f => pure (Function.update f a v)] := by
  induction L with
  | nil => cases ha
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨_, hndRest⟩
    by_cases hax : a = x
    · subst hax; simp [sampleFnD, List.erase_cons_head]
    · have haRest : a ∈ rest := by
        rcases List.mem_cons.mp ha with rfl | hr
        · exact absurd rfl hax
        · exact hr
      have herase : (x :: rest).erase a = x :: rest.erase a := List.erase_cons_tail (by simp [Ne.symm hax])
      rw [herase]
      simp only [sampleFnD, bind_assoc, pure_bind]
      trans 𝒮[m x >>= fun vx => m a >>= fun va => sampleFnD (rest.erase a) dflt m >>= fun f =>
          pure (Function.update (Function.update f a va) x vx)]
      · apply evalSPMF_bind_congr' _; intro vx
        simpa only [bind_assoc, pure_bind] using
          R97ProbBase.evalSPMF_bind_left (ih hndRest haRest) (fun f => pure (Function.update f x vx))
      · rw [evalSPMF_bind_bind_swap]
        apply evalSPMF_bind_congr' _; intro va
        apply evalSPMF_bind_congr' _; intro vx
        apply evalSPMF_bind_congr' _; intro f
        rw [Function.update_comm hax]

theorem sampleFnD_absorb {α β γ : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (dflt : β) (m : α → ProbComp β) (a : α) (ha : a ∈ L)
    (k : (α → β) → ProbComp γ) :
    𝒮[m a >>= fun v => sampleFnD L dflt m >>= fun f => k (Function.update f a v)] =
      𝒮[sampleFnD L dflt m >>= k] := by
  rw [R97ProbBase.evalSPMF_bind_left (sampleFnD_erase L hnd dflt m a ha) k]
  simp only [bind_assoc, pure_bind]
  trans 𝒮[m a >>= fun v => m a >>= fun v0 => sampleFnD (L.erase a) dflt m >>= fun f =>
      k (Function.update (Function.update f a v0) a v)]
  · apply evalSPMF_bind_congr' _; intro v
    simpa only [bind_assoc, pure_bind] using
      R97ProbBase.evalSPMF_bind_left (sampleFnD_erase L hnd dflt m a ha) (fun f => k (Function.update f a v))
  · apply evalSPMF_bind_congr' _; intro v
    have hupd : ∀ (v0 : β) (f : α → β), Function.update (Function.update f a v0) a v = Function.update f a v :=
      fun v0 f => Function.update_idem (f := f) (a := a) v0 v
    simp_rw [hupd]
    exact R97ProbBase.evalSPMF_bind_const_of_probFailure_zero (m a) (by simp) _

/-! ### 2. `shared_eager` for any absorbing hash sampler -/

def HashAbsorbs (D : Finset Query) (SH : ProbComp Hash) : Prop :=
  ∀ q ∈ D, ∀ (γ : Type) (k : Hash → ProbComp γ),
    𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u => SH >>= fun h => k (Function.update h q u)] =
      𝒮[SH >>= k]

def overlayC (c : QueryCache HashSpec) (h : Hash) : Hash := fun r => (c r).getD (h r)

theorem overlayC_empty (h : Hash) : overlayC ∅ h = h := by
  funext r; rfl

private theorem overlayC_update (c : QueryCache HashSpec) (h : Hash) (q : Query) (hc : c q = none)
    (v : BitVec 256) : overlayC (c.cacheQuery q v) h = overlayC c (Function.update h q v) := by
  funext r
  by_cases e : r = q
  · subst e; simp [overlayC, QueryCache.cacheQuery, hc]
  · simp [overlayC, QueryCache.cacheQuery, Function.update_of_ne e]

private theorem tail_mem' {α : Type} (q : World.Domain) (k : World.Range q → OracleComp World α)
    (x : World.Range q) :
    footprint (k x) ⊆ footprint ((liftM (World.query q) : OracleComp World _) >>= k) := by
  intro r hr
  cases q with
  | inl coin => exact (mem_footprint_query_inl coin k r).mpr ⟨x, hr⟩
  | inr q => exact (mem_footprint_query_inr q k r).mpr (Or.inr ⟨x, hr⟩)

theorem shared_eager_abs {α : Type} (program : OracleComp World α) (D : Finset Query)
    (all : footprint program ⊆ D) (SH : ProbComp Hash) (hSH : HashAbsorbs D SH) (c : QueryCache HashSpec) :
    𝒮[(simulateQ shared program).run' c] = 𝒮[SH >>= fun h => simulateQ (fixed (overlayC c h)) program] := by
  classical
  induction program using OracleComp.inductionOn generalizing c with
  | pure a =>
      simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
      exact (R97ProbBase.evalSPMF_bind_const_of_probFailure_zero SH (by simp) _).symm
  | query_bind q k ih =>
      have htail (x : World.Range q) := (tail_mem' q k x).trans all
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]
      change 𝒮[(shared q).run c >>= fun u => (simulateQ shared (k u.1)).run' u.2] = _
      cases q with
      | inl coin =>
          change 𝒮[((do let v ← query (spec := unifSpec) coin; pure (v, c)) : ProbComp _) >>= _] = _
          simp only [bind_assoc, pure_bind]
          trans 𝒮[(query (spec := unifSpec) coin : ProbComp _) >>= fun v => SH >>= fun h =>
              simulateQ (fixed (overlayC c h)) (k v)]
          · apply evalSPMF_bind_congr' _; intro v; exact ih v (htail v) c
          · rw [evalSPMF_bind_bind_swap]
            apply evalSPMF_bind_congr' _; intro h
            rw [simulateQ_bind, simulateQ_spec_query]; rfl
      | inr q =>
          have hq : q ∈ D := all ((mem_footprint_query_inr q k q).mpr (Or.inl rfl))
          change 𝒮[(HashSpec.randomOracle q).run c >>= _] = _
          rw [randomOracle.run_eq]
          simp only [simulateQ_bind, simulateQ_spec_query, fixed, pure_bind]
          cases hc : c q with
          | some v =>
              simp only [pure_bind]
              have h (h0 : Hash) : overlayC c h0 q = v := by simp [overlayC, hc]
              simp_rw [h]; exact ih v (htail v) c
          | none =>
              simp only [bind_assoc, pure_bind]
              let f : Hash → ProbComp α := fun h => simulateQ (fixed (overlayC c h)) (k (overlayC c h q))
              trans 𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v => SH >>= fun h => f (Function.update h q v)]
              · apply evalSPMF_bind_congr' _; intro v
                rw [ih v (htail v) (c.cacheQuery q v)]
                apply evalSPMF_bind_congr' _; intro h
                have hval : overlayC c (Function.update h q v) q = v := by simp [overlayC, hc]
                simp only [f, hval, overlayC_update c h q hc v]
              · exact hSH q hq α f

/-! ### 3. Fiber splitting (`unifFiber`, `unif_fiber_split`) -/

noncomputable def unifFiber {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β) (b : β) :
    ProbComp α := by
  classical
  exact if h : ∃ a, f a = b then
    haveI : Nonempty {a // f a = b} := ⟨⟨h.choose, h.choose_spec⟩⟩
    Subtype.val <$> @uniformSample {a // f a = b} (SampleableType.ofFintype {a // f a = b})
  else ($ᵗ α : ProbComp α)

theorem probOutput_unifFiber_self {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β)
    (a : α) : Pr[= a | unifFiber f (f a)] = ((Finset.univ.filter fun a' => f a' = f a).card : ℝ≥0∞)⁻¹ := by
  classical
  unfold unifFiber
  have h : ∃ a', f a' = f a := ⟨a, rfl⟩
  rw [dif_pos h]
  have : Nonempty {a' // f a' = f a} := ⟨⟨a, rfl⟩⟩
  have hinj := probOutput_map_injective
    (@uniformSample {a' // f a' = f a} (SampleableType.ofFintype {a' // f a' = f a}))
    (Subtype.val_injective) (⟨a, rfl⟩ : {a' // f a' = f a})
  refine hinj.trans ?_
  rw [@probOutput_uniformSample {a' // f a' = f a} (SampleableType.ofFintype {a' // f a' = f a})]
  congr 2; rw [Fintype.card_subtype]

theorem probOutput_unifFiber_ne {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β)
    {a : α} {b : β} (hb : ∃ a', f a' = b) (hne : f a ≠ b) : Pr[= a | unifFiber f b] = 0 := by
  classical
  unfold unifFiber
  rw [dif_pos hb, probOutput_map_eq_tsum_ite]
  refine ENNReal.tsum_eq_zero.mpr fun x => ?_
  rw [if_neg]; rintro rfl; exact hne x.2

theorem mem_support_unifFiber {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β)
    {b : β} (hb : ∃ a', f a' = b) {a : α} (ha : a ∈ support (unifFiber f b)) : f a = b := by
  classical
  unfold unifFiber at ha
  rw [dif_pos hb, support_map] at ha
  obtain ⟨x, _, rfl⟩ := ha; exact x.2

theorem unif_fiber_split {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β) :
    𝒮[($ᵗ α : ProbComp α)] = 𝒮[(f <$> ($ᵗ α : ProbComp α)) >>= unifFiber f] := by
  classical
  apply evalSPMF_ext; intro a
  rw [probOutput_bind_eq_tsum, tsum_eq_single (f a)]
  · rw [probOutput_unifFiber_self, probOutput_map, probEvent_uniformSample, probOutput_uniformSample]
    have hF : ((Finset.univ.filter fun a' => f a' = f a).card : ℝ≥0∞) ≠ 0 := by
      have : 0 < (Finset.univ.filter fun a' => f a' = f a).card := Finset.card_pos.mpr ⟨a, by simp⟩
      exact_mod_cast this.ne'
    rw [div_eq_mul_inv, mul_comm ((Finset.univ.filter fun a' => f a' = f a).card : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel hF (ENNReal.natCast_ne_top _), mul_one]
  · intro b hb
    by_cases hex : ∃ a', f a' = b
    · rw [probOutput_unifFiber_ne f hex (Ne.symm hb), mul_zero]
    · rw [probOutput_map_eq_tsum_ite]
      have : ∀ x : α, (if b = f x then Pr[= x | ($ᵗ α : ProbComp α)] else 0) = 0 := by
        intro x; rw [if_neg]; rintro rfl; exact hex ⟨x, rfl⟩
      simp only [this, tsum_zero, zero_mul]

theorem unif_fiber_split_bind {α β γ : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β)
    (k : α → ProbComp γ) :
    𝒮[($ᵗ α : ProbComp α) >>= k] = 𝒮[(f <$> ($ᵗ α : ProbComp α)) >>= fun b => unifFiber f b >>= k] := by
  rw [R97ProbBase.evalSPMF_bind_left (unif_fiber_split f) k, bind_assoc]

attribute [local irreducible] unifFiber

/-! ### 4. Randomizer group `G97 = ZMod (2^96)` ↔ `RVal = BitVec 96` -/

abbrev G97 : Type := ZMod (2 ^ 96)

instance neZero_two_pow_96 : NeZero (2 ^ 96 : ℕ) := ⟨by norm_num⟩

def toR (z : G97) : RVal := BitVec.ofNat R_BITS z.val

def ofR (r : RVal) : G97 := (r.toNat : G97)

theorem toR_toNat (z : G97) : (toR z).toNat = z.val := by
  unfold toR; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (ZMod.val_lt z)

theorem ofR_val (r : RVal) : (ofR r).val = r.toNat := by
  unfold ofR; rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt r.isLt

theorem toR_ofR (r : RVal) : toR (ofR r) = r :=
  BitVec.eq_of_toNat_eq (by rw [toR_toNat, ofR_val])

theorem ofR_toR (z : G97) : ofR (toR z) = z :=
  ZMod.val_injective _ (by rw [ofR_val, toR_toNat])

theorem ofR_injective : Function.Injective ofR := fun a b h => by
  rw [← toR_ofR a, ← toR_ofR b, h]

def lineG (r : G97) (i : ℕ) : G97 := r + (i : G97)

theorem toR_lineG (r : G97) (i : ℕ) : toR (lineG r i) = rAt (toR r) i := by
  apply BitVec.eq_of_toNat_eq
  rw [toR_toNat, lineG, ZMod.val_add, ZMod.val_natCast, rAt, BitVec.toNat_add, toR_toNat, BitVec.toNat_ofNat]

theorem ofR_rAt (r : RVal) (i : ℕ) : ofR (rAt r i) = lineG (ofR r) i := by
  rw [← toR_ofR r, ← toR_lineG, ofR_toR, toR_ofR]

noncomputable def r0Dist : ProbComp G97 := $ᵗ G97

theorem probOutput_r0Dist (z : G97) : Pr[= z | r0Dist] = ((2 ^ 96 : ℕ) : ℝ≥0∞)⁻¹ := by
  unfold r0Dist; rw [probOutput_uniformSample, ZMod.card]

theorem card_low96 (c : ℕ) (hc : c < 2 ^ 96) :
    ((Finset.range (2 ^ 256)).filter (fun n => n % 2 ^ 96 = c ∧ True)).card = 2 ^ 160 := by
  rw [show (2 : ℕ) ^ 256 = 2 ^ 96 * 2 ^ 160 by norm_num,
    card_range_mul_filter (2 ^ 96) (fun x => x = c) (fun _ => True),
    card_true, Finset.filter_eq', if_pos (Finset.mem_range.mpr hc), Finset.card_singleton, one_mul]

theorem probOutput_r0_scheme (z : G97) :
    Pr[= z | (fun a : BitVec 256 => ofR (rOfAns a)) <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      ((2 ^ 96 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [probOutput_map]
  have hpred : (fun a : BitVec 256 => ofR (rOfAns a) = z) =
      (fun a : BitVec 256 => a.toNat % 2 ^ 96 = z.val ∧ True) := by
    funext a; apply propext
    have hr : (rOfAns a).toNat = a.toNat % 2 ^ 96 := by
      unfold rOfAns; rw [toNat_extract, pow_zero, Nat.div_one]
    constructor
    · intro h; refine ⟨?_, trivial⟩; rw [← hr, ← ofR_val, h]
    · rintro ⟨h, -⟩; apply ZMod.val_injective; rw [ofR_val, hr, h]
  rw [hpred, probEvent_uniform_toNat 256 (fun n => n % 2 ^ 96 = z.val ∧ True),
    card_low96 z.val (ZMod.val_lt z)]
  unfold ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel.fr
  rw [show ((2 ^ 256 : ℕ) : ℝ≥0∞) = ((2 ^ 96 : ℕ) : ℝ≥0∞) * ((2 ^ 160 : ℕ) : ℝ≥0∞) by push_cast; ring]
  rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)), mul_assoc,
    ENNReal.inv_mul_cancel (by positivity) (by simp), mul_one]

theorem r0_scheme_law :
    𝒮[(fun a : BitVec 256 => ofR (rOfAns a)) <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = 𝒮[r0Dist] :=
  evalSPMF_ext fun z => by rw [probOutput_r0_scheme, probOutput_r0Dist]

/-! ### 5. Per-key path-rejection family `Pfam ω`, split hash sampler `SH`, and R97 table sampler `SR` -/

abbrev Sec : Type := FullSecrets M_FTS M_WOTS

instance nonempty_goodDigest : Nonempty GoodDigest := ⟨mkGoodDigestOfAns 0⟩

noncomputable instance sampleable_goodDigest : SampleableType GoodDigest :=
  SampleableType.ofFintype GoodDigest

noncomputable def distGD : ProbComp GoodDigest := $ᵗ GoodDigest

noncomputable def gd0 : GoodDigest := mkGoodDigestOfAns 0

/-- `M167_2832` R97 parameter bundle (for any acceptance bit and digest law). -/
noncomputable def prmM167 (acc : ProbComp Bool) (dist : ProbComp GoodDigest) : Prm G97 GoodDigest :=
  ⟨lineG, M_FTS, r0Dist, acc, dist, pure false⟩

/-- All four planted `H_wots` searches succeed at the digest's position. -/
noncomputable def accOK (ω : Sec) (gd : GoodDigest) : Bool := by
  classical
  exact decide (∀ l : Fin D_LAYERS, (plantedWots ω l (htPosToFin gd.htPos)).isSome = true)

theorem plantedSig_isSome_eq (ω : Sec) (msg : Message) (j : Nat) (gd : GoodDigest) :
    (plantedSig ω msg j gd).isSome = accOK ω gd := by
  classical
  unfold accOK
  by_cases h : ∀ l : Fin D_LAYERS, (plantedWots ω l (htPosToFin gd.htPos)).isSome = true
  · rw [decide_eq_true h]; exact (plantedSig_isSome_iff ω msg j gd).mpr h
  · rw [decide_eq_false h]
    cases hs : (plantedSig ω msg j gd).isSome
    · rfl
    · exact absurd ((plantedSig_isSome_iff ω msg j gd).mp hs) h

/-- Condition on the entire structural draw, including the first winning spine.
The message word is drawn only after this carry has been fixed. -/
noncomputable def decFam (ω : Sec) (a : BitVec 256) : Option GoodDigest :=
  match decodeHMsgTarget (l3CarryWith ω.v ω.spine) a with
  | none => none
  | some gd => if accOK ω gd = true then some gd else none

noncomputable def accF (ω : Sec) (a : BitVec 256) : Bool := (decFam ω a).isSome

noncomputable def distF (ω : Sec) : ProbComp GoodDigest :=
  unifFiber (accF ω) true >>= fun a =>
    match decFam ω a with
    | some g => pure g
    | none => distGD

/-- **The per-key family**: R97 with the planted path-rejection acceptance. -/
noncomputable def Pfam (ω : Sec) : Prm G97 GoodDigest :=
  prmM167 (accF ω <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))) (distF ω)

theorem accDist_Pfam (ω : Sec) :
    𝒮[accDist (Pfam ω)] = 𝒮[decFam ω <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  rw [map_eq_bind_pure_comp, unif_fiber_split_bind (accF ω)]
  unfold accDist Pfam prmM167
  dsimp only
  apply evalSPMF_bind_congr_support; intro b hb
  rw [support_map] at hb
  obtain ⟨a0, _, rfl⟩ := hb
  cases hb0 : accF ω a0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalSPMF_bind_congr_support (unifFiber (accF ω) false) (pure ∘ decFam ω)
      (fun _ => (pure none : ProbComp (Option GoodDigest))) (fun a ha => ?_)]
    · exact (R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _).symm
    · have hf : accF ω a = false := mem_support_unifFiber (accF ω) ⟨a0, hb0⟩ ha
      unfold accF at hf
      simp only [Function.comp, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hf ⊢
      rw [hf]
  · simp only [↓reduceIte, distF, bind_assoc]
    apply evalSPMF_bind_congr_support; intro a ha
    have hf : accF ω a = true := mem_support_unifFiber (accF ω) ⟨a0, hb0⟩ ha
    unfold accF at hf
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hf
    simp only [hg, pure_bind, Function.comp]

noncomputable def listN (D : Finset Query) : List Query := by
  classical exact (D.filter fun q => hMsgFrame q = none).toList

theorem exists_list_all (α : Type) [Fintype α] : ∃ L : List α, L.Nodup ∧ ∀ x, x ∈ L :=
  ⟨Finset.univ.toList, Finset.nodup_toList _, fun x => Finset.mem_toList.mpr (Finset.mem_univ x)⟩

noncomputable def listF : List ((RVal × Message) × Option GoodDigest) :=
  (exists_list_all ((RVal × Message) × Option GoodDigest)).choose
noncomputable def listT : List (G97 × Message) := (exists_list_all (G97 × Message)).choose

theorem listN_nodup (D : Finset Query) : (listN D).Nodup := by
  classical unfold listN; exact Finset.nodup_toList _
theorem mem_listN {D : Finset Query} {q : Query} (hq : q ∈ D) (hn : hMsgFrame q = none) : q ∈ listN D := by
  classical unfold listN; exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hq, hn⟩)
theorem listF_nodup : listF.Nodup := (exists_list_all ((RVal × Message) × Option GoodDigest)).choose_spec.1
theorem mem_listF (k : (RVal × Message) × Option GoodDigest) : k ∈ listF :=
  (exists_list_all ((RVal × Message) × Option GoodDigest)).choose_spec.2 k
theorem listT_nodup : listT.Nodup := (exists_list_all (G97 × Message)).choose_spec.1
theorem mem_listT (p : G97 × Message) : p ∈ listT := (exists_list_all (G97 × Message)).choose_spec.2 p

attribute [irreducible] listN listF listT

noncomputable def SN (D : Finset Query) : ProbComp (Query → BitVec 256) :=
  sampleFn (listN D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256))

noncomputable def SF (ω : Sec) : ProbComp ((RVal × Message) × Option GoodDigest → BitVec 256) :=
  sampleFnD listF 0 (fun k => unifFiber (decFam ω) k.2)

noncomputable def ST (ω : Sec) : ProbComp (G97 × Message → Option GoodDigest) :=
  sampleFn listT none (accDist (Pfam ω))

noncomputable def mergeH (gN : Query → BitVec 256) (fib : (RVal × Message) × Option GoodDigest → BitVec 256)
    (T : G97 × Message → Option GoodDigest) : Hash := fun q =>
  match hMsgFrame q with
  | some (r, m) => fib ((r, m), T (ofR r, m))
  | none => gN q

noncomputable def SH (D : Finset Query) (ω : Sec) : ProbComp Hash :=
  SN D >>= fun gN => SF ω >>= fun fib => ST ω >>= fun T => pure (mergeH gN fib T)

theorem mergeH_apply (gN : Query → BitVec 256) (fib : (RVal × Message) × Option GoodDigest → BitVec 256)
    (T : G97 × Message → Option GoodDigest) (q : Query) :
    mergeH gN fib T q = match hMsgFrame q with
      | some (r, m) => fib ((r, m), T (ofR r, m))
      | none => gN q := rfl

theorem mergeH_update_N (gN : Query → BitVec 256) (fib : (RVal × Message) × Option GoodDigest → BitVec 256)
    (T : G97 × Message → Option GoodDigest) {q : Query} (hq : hMsgFrame q = none) (u : BitVec 256) :
    Function.update (mergeH gN fib T) q u = mergeH (Function.update gN q u) fib T := by
  funext q'
  by_cases e : q' = q
  · subst e; rw [Function.update_self, mergeH_apply, hq, Function.update_self]
  · rw [Function.update_of_ne e, mergeH_apply, mergeH_apply]
    cases hmq : hMsgFrame q' with
    | none => rw [Function.update_of_ne e]
    | some rm => rfl

theorem mergeH_update_H (gN : Query → BitVec 256) (fib : (RVal × Message) × Option GoodDigest → BitVec 256)
    (T : G97 × Message → Option GoodDigest) (r : RVal) (m : Message) (o : Option GoodDigest) (v : BitVec 256) :
    Function.update (mergeH gN fib T) (wireHMsg r m) v =
      mergeH gN (Function.update fib ((r, m), o) v) (Function.update T (ofR r, m) o) := by
  funext q'
  by_cases e : q' = wireHMsg r m
  · subst e
    rw [Function.update_self, mergeH_apply, hMsgFrame_wireHMsg]
    dsimp only; rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne e, mergeH_apply, mergeH_apply]
    cases hmq : hMsgFrame q' with
    | none => rfl
    | some rm =>
      obtain ⟨r', m'⟩ := rm
      have hq' := wireHMsg_of_hMsgFrame hmq
      have hne : (r', m') ≠ (r, m) := by
        intro h
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact e hq'
      have hne2 : (ofR r', m') ≠ (ofR r, m) := by
        intro h
        rcases Prod.mk.inj h with ⟨hr, rfl⟩
        exact hne (by rw [ofR_injective hr])
      dsimp only
      rw [Function.update_of_ne hne2, Function.update_of_ne (fun h => hne (congrArg Prod.fst h))]

theorem swap2 {α β γ : Type} (A : ProbComp α) (B : ProbComp β) (f : α → β → ProbComp γ) :
    𝒮[A >>= fun a => B >>= fun b => f a b] = 𝒮[B >>= fun b => A >>= fun a => f a b] :=
  evalSPMF_bind_bind_swap A B f

theorem hashAbsorbs_SH (D : Finset Query) (ω : Sec) : HashAbsorbs D (SH D ω) := by
  intro q hqD γ k
  unfold SH
  simp only [bind_assoc, pure_bind]
  cases hmq : hMsgFrame q with
  | none =>
    simp only [mergeH_update_N _ _ _ hmq]
    exact sampleFn_update_absorb (listN D) (listN_nodup D) 0 _ (by simp) q (mem_listN hqD hmq)
      (fun gN => SF ω >>= fun fib => ST ω >>= fun T => k (mergeH gN fib T))
  | some rm =>
    obtain ⟨r, m⟩ := rm
    have hq := wireHMsg_of_hMsgFrame hmq
    subst hq
    rw [unif_fiber_split_bind (decFam ω)]
    rw [R97ProbBase.evalSPMF_bind_left (accDist_Pfam ω).symm]
    trans 𝒮[accDist (Pfam ω) >>= fun o => SN D >>= fun gN => unifFiber (decFam ω) o >>= fun v =>
        SF ω >>= fun fib => ST ω >>= fun T =>
          k (mergeH gN (Function.update fib ((r, m), o) v) (Function.update T (ofR r, m) o))]
    · apply evalSPMF_bind_congr'; intro o
      rw [swap2]
      apply evalSPMF_bind_congr'; intro gN
      apply evalSPMF_bind_congr'; intro v
      apply evalSPMF_bind_congr'; intro fib
      apply evalSPMF_bind_congr'; intro T
      rw [mergeH_update_H]
    trans 𝒮[accDist (Pfam ω) >>= fun o => SN D >>= fun gN => SF ω >>= fun fib => ST ω >>= fun T =>
        k (mergeH gN fib (Function.update T (ofR r, m) o))]
    · apply evalSPMF_bind_congr'; intro o
      apply evalSPMF_bind_congr'; intro gN
      exact sampleFnD_absorb listF listF_nodup 0 (fun k => unifFiber (decFam ω) k.2) ((r, m), o)
        (mem_listF _) (fun fib => ST ω >>= fun T => k (mergeH gN fib (Function.update T (ofR r, m) o)))
    rw [swap2]
    apply evalSPMF_bind_congr'; intro gN
    rw [swap2]
    apply evalSPMF_bind_congr'; intro fib
    exact sampleFn_update_absorb listT listT_nodup none (accDist (Pfam ω)) (by simp) (ofR r, m) (mem_listT _)
      (fun T => k (mergeH gN fib T))

/-- The R97 table sampler of one mixture point. -/
noncomputable def SR (D : Finset Query) (ω : Sec) : ProbComp (Tabs G97 Message GoodDigest) :=
  sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun pm =>
    ST ω >>= fun T => sampleFn listT gd0 (distF ω) >>= fun Gd =>
      pure ⟨fun m => ofR (rOfAns (pm m)), T, Gd⟩

theorem absorbs_SR (D : Finset Query) (ω : Sec) (hD : ∀ m, m ∈ listMsg D) : Absorbs (Pfam ω) (SR D ω) where
  r0 := by
    intro m γ k
    unfold SR
    simp only [bind_assoc, pure_bind]
    have hr0 : (Pfam ω).r0Dist = r0Dist := rfl
    rw [hr0, ← R97ProbBase.evalSPMF_bind_left r0_scheme_law, map_eq_bind_pure_comp, bind_assoc]
    simp only [Function.comp, pure_bind]
    have hupd : ∀ (pm : Message → BitVec 256) (u : BitVec 256),
        Function.update (fun m' => ofR (rOfAns (pm m'))) m (ofR (rOfAns u)) =
          fun m' => ofR (rOfAns (Function.update pm m u m')) := by
      intro pm u; funext m'
      by_cases e : m' = m
      · subst e; simp
      · simp [Function.update_of_ne e]
    simp only [hupd]
    exact sampleFn_update_absorb (listMsg D) (listMsg_nodup D) 0 _ (by simp) m (hD m)
      (fun pm => ST ω >>= fun T => sampleFn listT gd0 (distF ω) >>= fun Gd =>
        k ⟨fun m => ofR (rOfAns (pm m)), T, Gd⟩)
  T := by
    intro p γ k
    unfold SR; simp only [bind_assoc, pure_bind]; rw [swap2]
    apply evalSPMF_bind_congr'; intro pm
    exact sampleFn_update_absorb listT listT_nodup none (accDist (Pfam ω)) (by simp) p (mem_listT p)
      (fun T => sampleFn listT gd0 (distF ω) >>= fun Gd => k ⟨fun m => ofR (rOfAns (pm m)), T, Gd⟩)
  Gd := by
    intro p γ k
    unfold SR; simp only [bind_assoc, pure_bind]; rw [swap2]
    apply evalSPMF_bind_congr'; intro pm
    rw [swap2]
    apply evalSPMF_bind_congr'; intro T
    exact sampleFn_update_absorb listT listT_nodup gd0 (distF ω) (by simp) p (mem_listT p)
      (fun Gd => k ⟨fun m => ofR (rOfAns (pm m)), T, Gd⟩)

end ShrincsGolfCandidate.M167_2832.SecProjH
