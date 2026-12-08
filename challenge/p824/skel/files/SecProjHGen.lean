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
      𝒮[m a >>= fun v => sampleFnD (L.erase a) dflt m >>= fun f => pure (Function.update f a v)] := sorry

theorem sampleFnD_absorb {α β γ : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (dflt : β) (m : α → ProbComp β) (a : α) (ha : a ∈ L)
    (k : (α → β) → ProbComp γ) :
    𝒮[m a >>= fun v => sampleFnD L dflt m >>= fun f => k (Function.update f a v)] =
      𝒮[sampleFnD L dflt m >>= k] := sorry

/-! ### 2. `shared_eager` for any absorbing hash sampler -/

def HashAbsorbs (D : Finset Query) (SH : ProbComp Hash) : Prop :=
  ∀ q ∈ D, ∀ (γ : Type) (k : Hash → ProbComp γ),
    𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u => SH >>= fun h => k (Function.update h q u)] =
      𝒮[SH >>= k]

def overlayC (c : QueryCache HashSpec) (h : Hash) : Hash := fun r => (c r).getD (h r)

theorem overlayC_empty (h : Hash) : overlayC ∅ h = h := sorry

private theorem overlayC_update (c : QueryCache HashSpec) (h : Hash) (q : Query) (hc : c q = none)
    (v : BitVec 256) : overlayC (c.cacheQuery q v) h = overlayC c (Function.update h q v) := sorry

private theorem tail_mem' {α : Type} (q : World.Domain) (k : World.Range q → OracleComp World α)
    (x : World.Range q) :
    footprint (k x) ⊆ footprint ((liftM (World.query q) : OracleComp World _) >>= k) := sorry

theorem shared_eager_abs {α : Type} (program : OracleComp World α) (D : Finset Query)
    (all : footprint program ⊆ D) (SH : ProbComp Hash) (hSH : HashAbsorbs D SH) (c : QueryCache HashSpec) :
    𝒮[(simulateQ shared program).run' c] = 𝒮[SH >>= fun h => simulateQ (fixed (overlayC c h)) program] := sorry

/-! ### 3. Fiber splitting (`unifFiber`, `unif_fiber_split`) -/

noncomputable def unifFiber {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β) (b : β) :
    ProbComp α := by
  classical
  exact if h : ∃ a, f a = b then
    haveI : Nonempty {a // f a = b} := ⟨⟨h.choose, h.choose_spec⟩⟩
    Subtype.val <$> @uniformSample {a // f a = b} (SampleableType.ofFintype {a // f a = b})
  else ($ᵗ α : ProbComp α)

theorem probOutput_unifFiber_self {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β)
    (a : α) : Pr[= a | unifFiber f (f a)] = ((Finset.univ.filter fun a' => f a' = f a).card : ℝ≥0∞)⁻¹ := sorry

theorem probOutput_unifFiber_ne {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β)
    {a : α} {b : β} (hb : ∃ a', f a' = b) (hne : f a ≠ b) : Pr[= a | unifFiber f b] = 0 := sorry

theorem mem_support_unifFiber {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β)
    {b : β} (hb : ∃ a', f a' = b) {a : α} (ha : a ∈ support (unifFiber f b)) : f a = b := sorry

theorem unif_fiber_split {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β) :
    𝒮[($ᵗ α : ProbComp α)] = 𝒮[(f <$> ($ᵗ α : ProbComp α)) >>= unifFiber f] := sorry

theorem unif_fiber_split_bind {α β γ : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β)
    (k : α → ProbComp γ) :
    𝒮[($ᵗ α : ProbComp α) >>= k] = 𝒮[(f <$> ($ᵗ α : ProbComp α)) >>= fun b => unifFiber f b >>= k] := sorry

attribute [local irreducible] unifFiber

/-! ### 4. Randomizer group `G97 = ZMod (2^96)` ↔ `RVal = BitVec 96` -/

abbrev G97 : Type := ZMod (2 ^ 96)

instance neZero_two_pow_96 : NeZero (2 ^ 96 : ℕ) := ⟨by norm_num⟩

def toR (z : G97) : RVal := BitVec.ofNat R_BITS z.val

def ofR (r : RVal) : G97 := (r.toNat : G97)

theorem toR_toNat (z : G97) : (toR z).toNat = z.val := sorry

theorem ofR_val (r : RVal) : (ofR r).val = r.toNat := sorry

theorem toR_ofR (r : RVal) : toR (ofR r) = r := sorry

theorem ofR_toR (z : G97) : ofR (toR z) = z := sorry

theorem ofR_injective : Function.Injective ofR := sorry

def lineG (r : G97) (i : ℕ) : G97 := r + (i : G97)

theorem toR_lineG (r : G97) (i : ℕ) : toR (lineG r i) = rAt (toR r) i := sorry

theorem ofR_rAt (r : RVal) (i : ℕ) : ofR (rAt r i) = lineG (ofR r) i := sorry

noncomputable def r0Dist : ProbComp G97 := $ᵗ G97

theorem probOutput_r0Dist (z : G97) : Pr[= z | r0Dist] = ((2 ^ 96 : ℕ) : ℝ≥0∞)⁻¹ := sorry

theorem card_low96 (c : ℕ) (hc : c < 2 ^ 96) :
    ((Finset.range (2 ^ 256)).filter (fun n => n % 2 ^ 96 = c ∧ True)).card = 2 ^ 160 := sorry

theorem probOutput_r0_scheme (z : G97) :
    Pr[= z | (fun a : BitVec 256 => ofR (rOfAns a)) <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      ((2 ^ 96 : ℕ) : ℝ≥0∞)⁻¹ := sorry

theorem r0_scheme_law :
    𝒮[(fun a : BitVec 256 => ofR (rOfAns a)) <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = 𝒮[r0Dist] := sorry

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

attribute [local irreducible] plantedWots SecDetached.plantedSig Scheme.searchPadM Scheme.padNonzeroM

theorem plantedSig_isSome_eq (ω : Sec) (msg : Message) (j : Nat) (gd : GoodDigest) :
    (plantedSigZ ω msg j gd).isSome = accOK ω gd := sorry

/-- One `H_msg` answer through the planted secrets: accepted digest, or `none` (decode or path rejection). -/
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

/-- Row names for the same family used by the unsuffixed JOIN interface. -/
noncomputable abbrev decFamZ := decFam
noncomputable abbrev distFZ := distF
noncomputable abbrev PfamZ := Pfam

theorem accDist_Pfam (ω : Sec) :
    𝒮[accDist (Pfam ω)] = 𝒮[decFam ω <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := sorry

theorem accDist_PfamZ (ω : Sec) :
    𝒮[accDist (PfamZ ω)] = 𝒮[decFamZ ω <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := sorry

/-- A cell returning a digest certifies its four tapes, even on an exhausted forest. -/
theorem accOK_of_decFam {ω : Sec} {a : BitVec 256} {gd : GoodDigest}
    (h : decFam ω a = some gd) : accOK ω gd = true := sorry

noncomputable def listN (D : Finset Query) : List Query := by
  classical exact (D.filter fun q => hMsgFrame q = none).toList

theorem exists_list_all (α : Type) [Fintype α] : ∃ L : List α, L.Nodup ∧ ∀ x, x ∈ L := sorry

noncomputable def listF : List ((RVal × Message) × Option GoodDigest) :=
  (exists_list_all ((RVal × Message) × Option GoodDigest)).choose
noncomputable def listT : List (G97 × Message) := (exists_list_all (G97 × Message)).choose

theorem listN_nodup (D : Finset Query) : (listN D).Nodup := sorry
theorem mem_listN {D : Finset Query} {q : Query} (hq : q ∈ D) (hn : hMsgFrame q = none) : q ∈ listN D := sorry
theorem listF_nodup : listF.Nodup := sorry
theorem mem_listF (k : (RVal × Message) × Option GoodDigest) : k ∈ listF := sorry
theorem listT_nodup : listT.Nodup := sorry
theorem mem_listT (p : G97 × Message) : p ∈ listT := sorry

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
      | none => gN q := sorry

theorem mergeH_update_N (gN : Query → BitVec 256) (fib : (RVal × Message) × Option GoodDigest → BitVec 256)
    (T : G97 × Message → Option GoodDigest) {q : Query} (hq : hMsgFrame q = none) (u : BitVec 256) :
    Function.update (mergeH gN fib T) q u = mergeH (Function.update gN q u) fib T := sorry

theorem mergeH_update_H (gN : Query → BitVec 256) (fib : (RVal × Message) × Option GoodDigest → BitVec 256)
    (T : G97 × Message → Option GoodDigest) (r : RVal) (m : Message) (o : Option GoodDigest) (v : BitVec 256) :
    Function.update (mergeH gN fib T) (wireHMsg r m) v =
      mergeH gN (Function.update fib ((r, m), o) v) (Function.update T (ofR r, m) o) := sorry

theorem swap2 {α β γ : Type} (A : ProbComp α) (B : ProbComp β) (f : α → β → ProbComp γ) :
    𝒮[A >>= fun a => B >>= fun b => f a b] = 𝒮[B >>= fun b => A >>= fun a => f a b] := sorry

theorem hashAbsorbs_SH (D : Finset Query) (ω : Sec) : HashAbsorbs D (SH D ω) := sorry

/-- The R97 table sampler of one mixture point. -/
noncomputable def SR (D : Finset Query) (ω : Sec) : ProbComp (Tabs G97 Message GoodDigest) :=
  sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun pm =>
    ST ω >>= fun T => sampleFn listT gd0 (distF ω) >>= fun Gd =>
      pure ⟨fun m => ofR (rOfAns (pm m)), T, Gd⟩

theorem absorbs_SR (D : Finset Query) (ω : Sec) (hD : ∀ m, m ∈ listMsg D) : Absorbs (Pfam ω) (SR D ω) := sorry

end ShrincsGolfCandidate.M167_2832.SecProjH
