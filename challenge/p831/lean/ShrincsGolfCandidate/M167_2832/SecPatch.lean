-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.SecCircuit
import ShrincsGolfCandidate.M167_2832.SecFrame
import ShrincsGolfCandidate.M167_2832.SecTransfer

/-!
# `M167_2832` Sampling Primitives, Search-Prefix Overlay, and `H_wots` Patching Laws (`SecPatch.lean`)

Zero dependency on `Bgs4.Scheme`. Self-contained port of `WotsPatch2899` (§1–2) and
`BlindGame2899/Patch.lean` (§4a–4b) onto `M167_2832`'s 144-bit `C = 1` unranked WOTS+C decoder
(`K_HIT_144 = 100,462`, `N_HTX`, `unrankWotsEquiv`, `decodeHWotsTargetEquiv`, `carryShift`):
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
attribute [local irreducible] SecCircuit.topTrialsM Scheme.searchL3NonzeroM

/-! ### 1. Generic Sampling Primitives and Search-Target Patching Law -/

/-- Upper bound across all four HT layer counter limits (`htMaxCtr 3 = 3,342,171`). -/
def M_WOTS : Nat := 3342171

theorem M_WOTS_le_pow24 : M_WOTS ≤ 2 ^ 24 := by decide

theorem htMaxCtr_le_M_WOTS (l : Nat) : htMaxCtr l ≤ M_WOTS := by
  rcases l with _ | _ | _ | _ | k <;> simp [htMaxCtr, M_WOTS]

/-- Capped per-layer WOTS search budget (symbolic in `mWots`). -/
def htSearchCap (mWots l : Nat) : Nat := min mWots (htMaxCtr l)

theorem htSearchCap_le (mWots l : Nat) : htSearchCap mWots l ≤ mWots := Nat.min_le_left _ _

theorem htSearchCap_M_WOTS (l : Nat) : htSearchCap M_WOTS l = htMaxCtr l :=
  Nat.min_eq_right (htMaxCtr_le_M_WOTS l)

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
    𝒮[m1 >>= k] = 𝒮[m2 >>= k] := by
  simp only [evalSPMF_bind, h]

theorem uniform_map_equiv (e : BitVec 256 ≃ BitVec 256) :
    𝒮[e <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
    𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  apply evalSPMF_ext; intro y
  conv_lhs => rw [← e.apply_symm_apply y]
  rw [probOutput_map_injective _ e.injective]
  simp [probOutput_uniformSample]

theorem sampleVec_map_equiv (e : BitVec 256 ≃ BitVec 256) :
    ∀ M : Nat,
      𝒮[(fun v c => e (v c)) <$> sampleVec M] = 𝒮[sampleVec M] := by
  intro M
  induction M with
  | zero =>
    simp only [sampleVec, map_pure]
    congr 2; funext i; exact i.elim0
  | succ M ih =>
    have hsplit : (fun (v : Fin (M + 1) → BitVec 256) (c : Fin (M + 1)) => e (v c)) <$> sampleVec (M + 1) =
        ((e <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))) >>= fun y =>
          ((fun (v : Fin M → BitVec 256) (c : Fin M) => e (v c)) <$> sampleVec M) >>= fun tail =>
            pure (Fin.cons y tail)) := by
      simp only [sampleVec, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      congr 1; funext y; congr 1; funext tail; congr 1
      funext c; refine Fin.cases rfl (fun _ => rfl) c
    rw [hsplit, evalSPMF_bind_left (uniform_map_equiv e)]
    simp only [sampleVec, evalSPMF_bind]
    congr 1; funext y
    simp only [← evalSPMF_bind]
    exact evalSPMF_bind_left ih _

theorem evalSPMF_bind_const_of_probFailure_zero {α β : Type}
    (m : ProbComp α) (hm : Pr[⊥ | m] = 0) (k : ProbComp β) :
    𝒮[m >>= fun _ => k] = 𝒮[k] := by
  apply evalSPMF_ext; intro y
  rw [probOutput_bind_eq_tsum, ENNReal.tsum_mul_right, tsum_probOutput_eq_sub, hm, tsub_zero, one_mul]

theorem tsum_probOutput_of_probFailure_zero {α : Type}
    (m : ProbComp α) (hm : Pr[⊥ | m] = 0) :
    ∑' a : α, Pr[= a | m] = 1 := by
  rw [tsum_probOutput_eq_sub, hm, tsub_zero]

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
        𝒮[sampleVec M] := by
  intro M
  induction M with
  | zero =>
    simp only [sampleVec, pure_bind, patchAt]
    exact evalSPMF_bind_const_of_probFailure_zero sampleB hsamp _
  | succ M ih =>
    simp only [sampleVec, bind_assoc, pure_bind]
    have hinner : ∀ (y : BitVec 256),
        𝒮[sampleVec M >>= fun tail => sampleB >>= fun b =>
          pure (patchAt dec reencode (M + 1) (Fin.cons y tail) b)] =
        𝒮[sampleB >>= fun b => sampleVec M >>= fun tail =>
          pure (Fin.cons (match dec y with | none => y | some _ => reencode y b) tail)] := by
      intro y
      unfold patchAt; simp only [Fin.cons_zero, Fin.cons_succ]
      cases dec y with
      | some _ => exact evalSPMF_bind_bind_swap _ _ _
      | none =>
        have h1 : 𝒮[sampleVec M >>= fun tail => sampleB >>= fun b =>
            pure (Fin.cons (α := fun _ => BitVec 256) y (patchAt dec reencode M tail b))] =
            𝒮[sampleVec M >>= fun tail => pure (Fin.cons (α := fun _ => BitVec 256) y tail)] := by
          simpa only [bind_assoc, pure_bind] using
            evalSPMF_bind_left ih (fun t => pure (Fin.cons (α := fun _ => BitVec 256) y t))
        rw [h1]; symm; dsimp only
        exact evalSPMF_bind_const_of_probFailure_zero sampleB hsamp _
    rw [evalSPMF_bind_congr' _ hinner]
    simpa only [bind_assoc, pure_bind] using
      evalSPMF_bind_left hsingle (fun y => sampleVec M >>= fun tail => pure (Fin.cons (α := fun _ => BitVec 256) y tail))

theorem reencode_single_law {B F : Type} [DecidableEq F] (dec : BitVec 256 → Option B)
    (reencode : BitVec 256 → B → BitVec 256) (sampleB : ProbComp B) (hsamp : Pr[⊥ | sampleB] = 0)
    (pB : ENNReal) (hpB : ∀ b, Pr[= b | sampleB] = pB)
    (e : {a : BitVec 256 // (dec a).isSome = true} ≃ B × F)
    (he1 : ∀ a, dec a.1 = some (e a).1)
    (hre : ∀ (y : BitVec 256) (hy : (dec y).isSome = true) (b : B),
      reencode y b = (e.symm (b, (e ⟨y, hy⟩).2)).1) :
    𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => sampleB >>= fun b =>
      pure (match dec y with | none => y | some _ => reencode y b)] =
      𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  have hdecRe : ∀ y (hy : (dec y).isSome = true) b, dec (reencode y b) = some b := by
    intro y hy b; rw [hre y hy b, he1, Equiv.apply_symm_apply]
  apply evalSPMF_ext; intro z
  rw [probOutput_bind_eq_tsum, probOutput_uniformSample, card_bitVec_any 256]
  have hu256 : ∀ y : BitVec 256, Pr[= y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      ((2 ^ 256 : Nat) : ENNReal)⁻¹ := fun y => by rw [probOutput_uniformSample, card_bitVec_any 256]
  simp_rw [hu256]
  by_cases hzs : (dec z).isSome = true
  · let fz : F := (e ⟨z, hzs⟩).2
    let bz : B := (e ⟨z, hzs⟩).1
    let H : BitVec 256 → ENNReal := fun y =>
      if h : (dec y).isSome = true then (if (e ⟨y, h⟩).2 = fz then pB else 0) else 0
    have hL_pt : ∀ y : BitVec 256,
        Pr[= z | sampleB >>= fun b => pure (match dec y with | none => y | some _ => reencode y b)] = H y := by
      intro y
      by_cases hy : (dec y).isSome = true
      · obtain ⟨by0, hby⟩ := Option.isSome_iff_exists.mp hy
        dsimp only [H]; rw [dif_pos hy, hby]; dsimp only
        rw [probOutput_bind_eq_tsum]
        by_cases hfb : (e ⟨y, hy⟩).2 = fz
        · rw [if_pos hfb, tsum_eq_single bz]
          · have hz' : reencode y bz = z := by
              rw [hre y hy bz, hfb]; have : e.symm (bz, fz) = ⟨z, hzs⟩ := by simp [bz, fz]
              rw [this]
            simp only [hz', probOutput_pure, ↓reduceIte, mul_one, hpB]
          · intro b hne
            have hnez : z ≠ reencode y b := fun heq => by
              have h1 := hdecRe y hy b; rw [← heq, he1 ⟨z, hzs⟩] at h1
              exact hne (Option.some.inj h1).symm
            rw [probOutput_pure, if_neg hnez, mul_zero]
        · rw [if_neg hfb]
          refine ENNReal.tsum_eq_zero.mpr fun b => ?_
          have hnez : z ≠ reencode y b := fun heq => by
            apply hfb
            have h1 : (⟨reencode y b, by rw [hdecRe y hy b]; rfl⟩ :
                {a : BitVec 256 // (dec a).isSome = true}) = e.symm (b, (e ⟨y, hy⟩).2) :=
              Subtype.ext (hre y hy b)
            have h2 : (⟨z, hzs⟩ : {a : BitVec 256 // (dec a).isSome = true}) =
                ⟨reencode y b, by rw [hdecRe y hy b]; rfl⟩ := Subtype.ext heq
            have h3 := congrArg (fun a => (e a).2) (h2.trans h1)
            simp only [Equiv.apply_symm_apply] at h3; exact h3.symm
          rw [probOutput_pure, if_neg hnez, mul_zero]
      · have hnone : dec y = none := Option.not_isSome_iff_eq_none.mp hy
        dsimp only [H]; rw [dif_neg hy, hnone]; dsimp only
        have hyz : z ≠ y := fun heq => by rw [← heq] at hy; exact hy hzs
        rw [probOutput_bind_eq_tsum]
        exact ENNReal.tsum_eq_zero.mpr fun b => by rw [probOutput_pure, if_neg hyz, mul_zero]
    simp_rw [hL_pt]
    have hzero : ∀ y : BitVec 256, y ∉ { a : BitVec 256 | (dec a).isSome = true } →
        ((2 ^ 256 : Nat) : ENNReal)⁻¹ * H y = 0 := by
      intro y hy; simp only [Set.mem_ofPred_eq] at hy; simp [H, hy]
    have hind : (∑' y : BitVec 256, ((2 ^ 256 : Nat) : ENNReal)⁻¹ * H y) =
        ∑' y : { a : BitVec 256 // (dec a).isSome = true }, ((2 ^ 256 : Nat) : ENNReal)⁻¹ * H y.1 := by
      refine (tsum_subtype_eq_of_support_subset (s := { a : BitVec 256 | (dec a).isSome = true }) ?_).symm
      intro y hy; by_contra hn; exact hy (hzero y hn)
    rw [hind, ← Equiv.tsum_eq e.symm, ENNReal.tsum_prod', ENNReal.tsum_comm, tsum_eq_single fz]
    · have hinner : ∀ b : B, ((2 ^ 256 : Nat) : ENNReal)⁻¹ * H (e.symm (b, fz)).1 =
          ((2 ^ 256 : Nat) : ENNReal)⁻¹ * Pr[= b | sampleB] := by
        intro b; dsimp only [H]
        have hs := (e.symm (b, fz)).2; rw [dif_pos hs]
        have : (e ⟨(e.symm (b, fz)).1, hs⟩) = (b, fz) := by rw [Subtype.coe_eta, Equiv.apply_symm_apply]
        rw [this, if_pos rfl, hpB]
      simp_rw [hinner]
      rw [ENNReal.tsum_mul_left, tsum_probOutput_of_probFailure_zero sampleB hsamp, mul_one]
    · intro f hne
      refine ENNReal.tsum_eq_zero.mpr fun b => ?_
      dsimp only [H]; have hs := (e.symm (b, f)).2; rw [dif_pos hs]
      have : (e ⟨(e.symm (b, f)).1, hs⟩) = (b, f) := by rw [Subtype.coe_eta, Equiv.apply_symm_apply]
      rw [this, if_neg hne, mul_zero]
  · have hnone : dec z = none := Option.not_isSome_iff_eq_none.mp hzs
    trans (∑' y : BitVec 256, ((2 ^ 256 : Nat) : ENNReal)⁻¹ * if y = z then 1 else 0)
    · apply tsum_congr; intro y; congr 1
      by_cases hy : (dec y).isSome = true
      · obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.mp hy
        rw [hb0]; dsimp only
        have hyz : y ≠ z := fun heq => by rw [heq] at hy; exact hzs hy
        rw [if_neg hyz, probOutput_bind_eq_tsum]
        refine ENNReal.tsum_eq_zero.mpr fun b => ?_
        have hne : z ≠ reencode y b := fun heq => by
          have := hdecRe y hy b; rw [← heq, hnone] at this; cases this
        rw [probOutput_pure, if_neg hne, mul_zero]
      · rw [Option.not_isSome_iff_eq_none.mp hy]; dsimp only
        rw [probOutput_bind_eq_tsum]
        by_cases hyz : y = z
        · subst hyz
          simp only [probOutput_pure, ↓reduceIte, mul_one, tsum_probOutput_of_probFailure_zero sampleB hsamp]
        · rw [if_neg hyz]
          exact ENNReal.tsum_eq_zero.mpr fun b => by rw [probOutput_pure, if_neg (Ne.symm hyz), mul_zero]
    rw [tsum_eq_single z (fun y hy => by simp [hy])]
    simp

/-! ### 2. `M167_2832` 144-Bit `C = 1` Unranked `H_wots` Patching Law (`K_HIT_144 = 100,462`) -/

abbrev ValidWots (l : Nat) := { v : WotsDigits // wotsValidX l v }

def decodeHWots0 (l : Nat) (ans : BitVec 256) : Option WotsDigits :=
  decodeHWotsTarget l 0 ans

theorem decodeHWots0_some_iff (l : Nat) (ans : BitVec 256) (v : WotsDigits) :
    decodeHWots0 l ans = some v ↔
      wotsValidX l v ∧
        hWotsX144 ans < K_HIT_144 * htCarryT l * N_HTX l ∧
        hWotsX144 ans % N_HTX l = rankWots l v ∧
        (hWotsX144 ans / N_HTX l) % htCarryT l = 0 := by
  unfold decodeHWots0
  rw [decodeHWotsTarget_some_iff, decodeHWotsCarry_some_iff]
  simp [htCarryT_pos l]

theorem decodeHWots0_validX {l : Nat} {ans : BitVec 256} {v : WotsDigits}
    (h : decodeHWots0 l ans = some v) : wotsValidX l v :=
  ((decodeHWots0_some_iff l ans v).mp h).1

theorem decodeHWotsTarget_carryShift (l c : Nat) (hc : c < htCarryT l) (y : BitVec 256) :
    decodeHWotsTarget l c (carryShift l c y) = decodeHWots0 l y :=
  carryShift_decodeHWotsTarget hc y

theorem decodeHWotsTarget_eq_decodeHWots0_symm (l c : Nat) (hc : c < htCarryT l) (y : BitVec 256) :
    decodeHWotsTarget l c y = decodeHWots0 l ((carryShift l c).symm y) := by
  rw [← decodeHWotsTarget_carryShift l c hc ((carryShift l c).symm y), Equiv.apply_symm_apply]

noncomputable def validWotsEquiv (l : Nat) : ValidWots l ≃ Fin ((N_HTX l - 1) + 1) :=
  (unrankWotsEquiv l).symm.trans (finCongr (Nat.sub_add_cancel (nHtx_pos l)).symm)

noncomputable def sampleValidWots (l : Nat) : ProbComp (ValidWots l) :=
  (validWotsEquiv l).symm <$> ($ᵗ Fin ((N_HTX l - 1) + 1) : ProbComp (Fin ((N_HTX l - 1) + 1)))

@[simp] theorem probFailure_sampleValidWots (l : Nat) : Pr[⊥ | sampleValidWots l] = 0 := by
  simp [sampleValidWots]

theorem probOutput_sampleValidWots (l : Nat) (v : ValidWots l) :
    Pr[= v | sampleValidWots l] = (N_HTX l : ENNReal)⁻¹ := by
  unfold sampleValidWots
  conv_lhs => rw [← (validWotsEquiv l).symm_apply_apply v]
  rw [probOutput_map_injective _ (validWotsEquiv l).symm.injective ((validWotsEquiv l) v)]
  simp only [probOutput_uniformSample, Fintype.card_fin]
  rw [Nat.sub_add_cancel (nHtx_pos l)]

def decodeValidWots (l : Nat) (y : BitVec 256) : Option (ValidWots l) :=
  match h : decodeHWots0 l y with
  | none => none
  | some w => some ⟨w, decodeHWots0_validX h⟩

theorem decodeValidWots_eq_none_iff (l : Nat) (y : BitVec 256) :
    decodeValidWots l y = none ↔ decodeHWots0 l y = none := by
  unfold decodeValidWots; split <;> simp_all

theorem decodeValidWots_eq_some_iff (l : Nat) (y : BitVec 256) (v : ValidWots l) :
    decodeValidWots l y = some v ↔ decodeHWots0 l y = some v.1 := by
  unfold decodeValidWots
  split
  · next h => simp [h]
  · next w h =>
    simp only [h, Option.some.injEq]
    exact ⟨fun hv => congrArg Subtype.val hv, fun hw => Subtype.ext hw⟩

theorem decodeValidWots_isSome_iff (l : Nat) (y : BitVec 256) :
    (decodeValidWots l y).isSome = (decodeHWots0 l y).isSome := by
  unfold decodeValidWots; split <;> simp_all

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
    decodeValidWots l a.1 = some (wotsAcceptEquiv l a).1 := by
  rw [decodeValidWots_eq_some_iff]
  have ha0 : (decodeHWots0 l a.1).isSome = true := by rw [← decodeValidWots_isSome_iff]; exact a.2
  obtain ⟨hlt, hcy⟩ := (decodeHWotsTarget_isSome_iff l 0 a.1).mp ha0
  rw [decodeHWots0_some_iff]
  have hrm : hWotsX144 a.1 % N_HTX l < N_HTX l := Nat.mod_lt _ (nHtx_pos l)
  refine ⟨unrankWots_validX hrm, hlt, ?_, hcy⟩
  exact (rankWots_unrankWots hrm).symm

private theorem reencodeWots_eq_symm (l : Nat) (y : BitVec 256) (hy : (decodeValidWots l y).isSome = true)
    (v : ValidWots l) :
    reencodeWots l y v = ((wotsAcceptEquiv l).symm (v, (wotsAcceptEquiv l ⟨y, hy⟩).2)).1 := by
  have hr : ((unrankWotsEquiv l).symm v).val = rankWots l v.1 := by
    have h1 : (unrankWotsEquiv l).symm v = ⟨rankWots l v.1, rankWots_lt v.2⟩ := by
      apply (unrankWotsEquiv l).injective
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext (unrankWots_rankWots v.2).symm
    exact congrArg Fin.val h1
  unfold reencodeWots wotsAcceptEquiv
  simp only [Equiv.symm_trans_apply, Equiv.trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Equiv.refl_symm, Equiv.refl_apply, Equiv.subtypeEquivRight_apply, Prod.map]
  change hwBuild144 _ _ = hwBuild144 _ _
  congr 1; simp only [hr, Nat.zero_add]; rfl

theorem decodeValidWots_reencodeWots (l : Nat) (y : BitVec 256) (v v0 : ValidWots l)
    (hy : decodeValidWots l y = some v0) :
    decodeValidWots l (reencodeWots l y v) = some v := by
  have his : (decodeValidWots l y).isSome = true := by rw [hy]; rfl
  rw [reencodeWots_eq_symm l y his v, wotsAcceptEquiv_fst, Equiv.apply_symm_apply]

theorem patchWots_law (l M : Nat) :
    𝒮[sampleVec M >>= fun raw => sampleValidWots l >>= fun v =>
      pure (patchAt (decodeValidWots l) (reencodeWots l) M raw v)] =
    𝒮[sampleVec M] := by
  apply patchAt_law (decodeValidWots l) (reencodeWots l) (sampleValidWots l) (probFailure_sampleValidWots l)
  exact reencode_single_law (decodeValidWots l) (reencodeWots l) (sampleValidWots l)
    (probFailure_sampleValidWots l) (N_HTX l : ENNReal)⁻¹ (probOutput_sampleValidWots l)
    (wotsAcceptEquiv l) (wotsAcceptEquiv_fst l) (reencodeWots_eq_symm l)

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
    Pr[⊥ | sampleFn L dflt m] = 0 := by
  induction L with
  | nil => simp [sampleFn]
  | cons a rest ih => simp [sampleFn]

theorem sampleFn_erase {α β : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup) (dflt : β)
    (m : ProbComp β) (a : α) (ha : a ∈ L) :
    𝒮[sampleFn L dflt m] =
      𝒮[m >>= fun v => sampleFn (L.erase a) dflt m >>= fun f => pure (Function.update f a v)] := by
  induction L with
  | nil => cases ha
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨_, hndRest⟩
    by_cases hax : a = x
    · subst hax; simp [sampleFn, List.erase_cons_head]
    · have haRest : a ∈ rest := by
        rcases List.mem_cons.mp ha with rfl | hr; exact absurd rfl hax; exact hr
      rw [List.erase_cons_tail (by simp [Ne.symm hax])]
      simp only [sampleFn, bind_assoc, pure_bind]
      trans 𝒮[m >>= fun vx => m >>= fun va => sampleFn (rest.erase a) dflt m >>= fun f =>
          pure (Function.update (Function.update f a va) x vx)]
      · apply evalSPMF_bind_congr' _; intro vx
        simpa only [bind_assoc, pure_bind] using
          evalSPMF_bind_left (ih hndRest haRest) (fun f => pure (Function.update f x vx))
      · rw [evalSPMF_bind_bind_swap]
        apply evalSPMF_bind_congr' _; intro va
        apply evalSPMF_bind_congr' _; intro vx
        apply evalSPMF_bind_congr' _; intro f
        rw [Function.update_comm hax]

theorem sampleFn_update_absorb {α β γ : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (dflt : β) (m : ProbComp β) (hm : Pr[⊥ | m] = 0) (a : α) (ha : a ∈ L)
    (k : (α → β) → ProbComp γ) :
    𝒮[m >>= fun v => sampleFn L dflt m >>= fun f => k (Function.update f a v)] =
      𝒮[sampleFn L dflt m >>= k] := by
  rw [evalSPMF_bind_left (sampleFn_erase L hnd dflt m a ha) k]
  simp only [bind_assoc, pure_bind]
  trans 𝒮[m >>= fun v => m >>= fun v0 => sampleFn (L.erase a) dflt m >>= fun f =>
      k (Function.update (Function.update f a v0) a v)]
  · apply evalSPMF_bind_congr' _; intro v
    simpa only [bind_assoc, pure_bind] using
      evalSPMF_bind_left (sampleFn_erase L hnd dflt m a ha) (fun f => k (Function.update f a v))
  · apply evalSPMF_bind_congr' _; intro v
    have hupd : ∀ (v0 : β) (f : α → β), Function.update (Function.update f a v0) a v = Function.update f a v :=
      fun v0 f => Function.update_idem (f := f) (a := a) v0 v
    simp_rw [hupd]
    exact evalSPMF_bind_const_of_probFailure_zero m hm _

theorem uniform_combinePrfAns :
    𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
        ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun hi => pure (combinePrfAns lo hi)] =
      𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  apply evalSPMF_ext; intro y
  rw [probOutput_bind_eq_tsum, probOutput_uniformSample, card_bitVec_any 256]
  have hlo : ∀ lo : BitVec 128,
      Pr[= y | ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun hi => pure (combinePrfAns lo hi)] =
      if lo = y.extractLsb' 0 128 then ((2 ^ 128 : Nat) : ENNReal)⁻¹ else 0 := by
    intro lo; rw [probOutput_bind_eq_tsum]
    by_cases h : lo = y.extractLsb' 0 128
    · subst h; rw [if_pos rfl, tsum_eq_single (y.extractLsb' 128 128)]
      · have hre : combinePrfAns (y.extractLsb' 0 128) (y.extractLsb' 128 128) = y := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi'
          simp only [combinePrfAns, BitVec.getLsbD_append]
          by_cases h128 : i < 128
          · simp [h128]
          · simp [h128, show i - 128 < 128 by omega, show 128 + (i - 128) = i by omega]
        simp [hre, probOutput_uniformSample, card_bitVec_any 128]
      · intro hi hne
        have hne' : y ≠ combinePrfAns (y.extractLsb' 0 128) hi := fun heq => by
          have := congrArg (fun a => a.extractLsb' 128 128) heq; simp at this; exact hne this.symm
        simp [hne']
    · rw [if_neg h]; refine ENNReal.tsum_eq_zero.mpr fun hi => ?_
      have hne' : y ≠ combinePrfAns lo hi := fun heq => by
        have := congrArg (fun a => a.extractLsb' 0 128) heq; simp at this; exact h this.symm
      simp [hne']
  simp_rw [hlo]
  rw [tsum_eq_single (y.extractLsb' 0 128) (fun lo hne => by simp [hne])]
  simp only [↓reduceIte, probOutput_uniformSample, card_bitVec_any 128]
  rw [← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
  congr 1; norm_cast

theorem uniform_combinePrfAns_lo :
    𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
        pure (combinePrfAns lo (y.extractLsb' 128 128))] =
      𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  have h1 : 𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
      pure (combinePrfAns lo (y.extractLsb' 128 128))] =
      𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
        ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun _lo0 =>
        ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun hi =>
        pure (combinePrfAns lo hi)] := by
    apply evalSPMF_bind_congr' _; intro lo
    simpa only [bind_assoc, pure_bind, extractHi_combinePrfAns] using
      evalSPMF_bind_left uniform_combinePrfAns.symm (fun y => pure (combinePrfAns lo (y.extractLsb' 128 128)))
  rw [h1]
  have h2 : 𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
      ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun _lo0 =>
      ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun hi =>
      pure (combinePrfAns lo hi)] =
      𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
        ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun hi =>
        pure (combinePrfAns lo hi)] := by
    apply evalSPMF_bind_congr' _; intro lo
    exact evalSPMF_bind_const_of_probFailure_zero ($ᵗ BitVec 128) (by simp) _
  rw [h2]; exact uniform_combinePrfAns

theorem tableDraw_update_absorb {α : Type} (D : Finset Query) (q : Query) (hq : q ∈ D)
    (k : (D → BitVec 256) → ProbComp α) :
    𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v => tableDraw D >>= fun g =>
      k (Function.update g ⟨q, hq⟩ v)] =
      𝒮[tableDraw D >>= k] := by
  classical
  unfold tableDraw
  let _ : SampleableType (D → BitVec 256) := tableSampler D
  have h := evalSPMF_uniformSample_bind_update (R := BitVec 256) (⟨q, hq⟩ : D)
  have he := congrArg (fun m => m >>= fun t => 𝒮[k t]) h
  simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he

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
      𝒮[tableDraw D >>= fun g => k (completeRows D use c g)] := by
  classical
  induction p using OracleComp.inductionOn generalizing c with
  | pure x => rw [Budgets.roRun_pure, pure_bind]
  | query_bind q f ih =>
    change 𝒮[Budgets.roRun (hQuery q >>= f) c >>= _] = _
    rw [Budgets.roRun_bind, Budgets.roRun_hQuery, bind_assoc, randomOracle.run_eq]
    cases cached : c q with
    | some v => simpa only [pure_bind] using ih v c
    | none =>
      simp only [bind_assoc, pure_bind]
      trans 𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
        tableDraw D >>= fun g => k (completeRows D use (c.cacheQuery q v) g)]
      · apply evalSPMF_bind_congr' _; intro v; exact ih v _
      · by_cases active : q ∈ D ∧ use q
        · have commute (v : BitVec 256) (g : D → BitVec 256) :
              completeRows D use (c.cacheQuery q v) g =
                completeRows D use c (Function.update g ⟨q, active.1⟩ v) := by
            funext x
            by_cases e : x.val = q
            · have ex : x = ⟨q, active.1⟩ := Subtype.ext e
              subst x
              simp only [completeRows, active.2, if_true, QueryCache.cacheQuery, Function.update_self,
                cached, Option.getD_some, Option.getD_none]
            · have ex : x ≠ ⟨q, active.1⟩ := fun eq => e (congrArg Subtype.val eq)
              simp only [completeRows, QueryCache.cacheQuery_of_ne _ _ e, Function.update_of_ne ex]
          simp_rw [commute]
          exact tableDraw_update_absorb D q active.1 (fun g => k (completeRows D use c g))
        · have ignored (v : BitVec 256) (g : D → BitVec 256) :
              completeRows D use (c.cacheQuery q v) g = completeRows D use c g := by
            funext x
            by_cases keep : use x.val
            · have e : x.val ≠ q := fun eq => active ⟨eq ▸ x.property, eq ▸ keep⟩
              simp only [completeRows, keep, if_true, QueryCache.cacheQuery_of_ne _ _ e]
            · simp only [completeRows, keep, if_false]
          simp_rw [ignored]
          exact evalSPMF_bind_const_of_probFailure_zero _ (by simp) _

theorem tableDraw_update_lo_absorb {α : Type} (D : Finset Query) (q : Query) (hq : q ∈ D)
    (k : (D → BitVec 256) → ProbComp α) :
    𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo => tableDraw D >>= fun g =>
      k (Function.update g ⟨q, hq⟩ (combinePrfAns lo ((g ⟨q, hq⟩).extractLsb' 128 128)))] =
      𝒮[tableDraw D >>= k] := by
  have h1 : 𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo => tableDraw D >>= fun g =>
      k (Function.update g ⟨q, hq⟩ (combinePrfAns lo ((g ⟨q, hq⟩).extractLsb' 128 128)))] =
      𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
        tableDraw D >>= fun g =>
        k (Function.update g ⟨q, hq⟩ (combinePrfAns lo (y.extractLsb' 128 128)))] := by
    apply evalSPMF_bind_congr' _; intro lo; symm
    have hab := tableDraw_update_absorb D q hq (fun g =>
      k (Function.update g ⟨q, hq⟩ (combinePrfAns lo ((g ⟨q, hq⟩).extractLsb' 128 128))))
    have heq : ∀ (y : BitVec 256) (g : D → BitVec 256),
        Function.update (Function.update g ⟨q, hq⟩ y) ⟨q, hq⟩
          (combinePrfAns lo (((Function.update g ⟨q, hq⟩ y) ⟨q, hq⟩).extractLsb' 128 128)) =
        Function.update g ⟨q, hq⟩ (combinePrfAns lo (y.extractLsb' 128 128)) := by
      intro y g; simp only [Function.update_self, Function.update_idem]
    simpa only [heq] using hab
  rw [h1]
  have h2 : 𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
      tableDraw D >>= fun g =>
      k (Function.update g ⟨q, hq⟩ (combinePrfAns lo (y.extractLsb' 128 128)))] =
      𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
        tableDraw D >>= fun g => k (Function.update g ⟨q, hq⟩ v)] := by
    simpa only [bind_assoc, pure_bind] using
      evalSPMF_bind_left uniform_combinePrfAns_lo (fun v => tableDraw D >>= fun g => k (Function.update g ⟨q, hq⟩ v))
  rw [h2]; exact tableDraw_update_absorb D q hq k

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
        (∀ c, inSearchPrefix dec M raw c ↔ c ≤ c0) := by
  intro M
  induction M with
  | zero => intro raw c0 b h; simp [firstSome] at h
  | succ M ih =>
    intro raw c0 b h
    unfold firstSome at h
    cases h0 : dec (raw 0) with
    | some b0 =>
      rw [h0] at h; injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      refine ⟨Nat.zero_lt_succ M, h0, fun c' hc' => absurd hc' (Nat.not_lt_zero _), fun c => ?_⟩
      constructor
      · rintro ⟨hc, hprev⟩; by_contra hpos
        have hlt : 0 < c := by omega
        have := hprev 0 hlt
        rw [show (⟨0, lt_trans hlt hc⟩ : Fin (M + 1)) = 0 from rfl, h0] at this; cases this
      · intro hle
        have hc0 : c = 0 := by omega
        subst hc0
        exact ⟨Nat.zero_lt_succ M, fun c' hc' => absurd hc' (Nat.not_lt_zero _)⟩
    | none =>
      rw [h0] at h
      cases ht : firstSome dec M (fun i => raw i.succ) with
      | none => rw [ht] at h; simp at h
      | some p =>
        rw [ht] at h; rcases p with ⟨c1, b1⟩
        change some (c1 + 1, b1) = some (c0, b) at h
        injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        obtain ⟨hc1, hdec1, hprev1, hpref1⟩ := ih (fun i => raw i.succ) c1 b1 ht
        refine ⟨Nat.succ_lt_succ hc1, hdec1, ?_, fun c => ?_⟩
        · intro c' hc'; cases c' with
          | zero => exact h0
          | succ k => exact hprev1 k (Nat.lt_of_succ_lt_succ hc')
        · constructor
          · rintro ⟨hc, hprev⟩; cases c with
            | zero => exact Nat.zero_le _
            | succ k =>
              have hk : inSearchPrefix dec M (fun i => raw i.succ) k :=
                ⟨Nat.lt_of_succ_lt_succ hc, fun c' hc' => hprev (c' + 1) (Nat.succ_lt_succ hc')⟩
              exact Nat.succ_le_succ ((hpref1 k).mp hk)
          · intro hle; cases c with
            | zero => exact ⟨Nat.zero_lt_succ M, fun c' hc' => absurd hc' (Nat.not_lt_zero _)⟩
            | succ k =>
              obtain ⟨hk, hprevk⟩ := (hpref1 k).mpr (Nat.le_of_succ_le_succ hle)
              refine ⟨Nat.succ_lt_succ hk, fun c' hc' => ?_⟩
              cases c' with
              | zero => exact h0
              | succ j => exact hprevk j (Nat.lt_of_succ_lt_succ hc')

theorem firstSome_none_spec {β : Type} (dec : BitVec 256 → Option β) :
    ∀ (M : Nat) (raw : Fin M → BitVec 256),
      firstSome dec M raw = none →
      (∀ c (hc : c < M), dec (raw ⟨c, hc⟩) = none) ∧
      (∀ c, inSearchPrefix dec M raw c ↔ c < M) := by
  intro M
  induction M with
  | zero =>
    intro raw _; exact ⟨fun c hc => absurd hc (Nat.not_lt_zero _),
      fun c => ⟨fun ⟨hc, _⟩ => hc, fun hc => absurd hc (Nat.not_lt_zero _)⟩⟩
  | succ M ih =>
    intro raw h; unfold firstSome at h
    cases h0 : dec (raw 0) with
    | some _ => rw [h0] at h; cases h
    | none =>
      rw [h0] at h
      cases ht : firstSome dec M (fun i => raw i.succ) with
      | some _ => rw [ht] at h; simp at h
      | none =>
        obtain ⟨hdec, _⟩ := ih (fun i => raw i.succ) ht
        refine ⟨fun c hc => ?_, fun c => ?_⟩
        · cases c with
          | zero => exact h0
          | succ k => exact hdec k (Nat.lt_of_succ_lt_succ hc)
        · constructor
          · rintro ⟨hc, _⟩; exact hc
          · intro hc; refine ⟨hc, fun c' hc' => ?_⟩
            cases c' with
            | zero => exact h0
            | succ j => exact hdec j (by omega)

theorem eval_searchLoop_eq_firstSome {β : Type} (h : Hash) (qAt : Nat → Query)
    (dec : BitVec 256 → Option β) :
    ∀ (M start : Nat) (raw : Fin M → BitVec 256),
      (∀ (c : Fin M), inSearchPrefix dec M raw c.val → h (qAt (start + c.val)) = raw c) →
      evalWithAnswerFn h (searchLoop qAt dec M start) =
        (fun p => (start + p.1, p.2)) <$> firstSome dec M raw := by
  intro M
  induction M with
  | zero => intro start raw _; simp [searchLoop, firstSome]
  | succ M ih =>
    intro start raw hag
    unfold searchLoop firstSome
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have h0in : inSearchPrefix dec (M + 1) raw 0 :=
      ⟨Nat.zero_lt_succ M, fun c' hc' => absurd hc' (Nat.not_lt_zero _)⟩
    have hq0 : h (qAt start) = raw 0 := by simpa using hag 0 h0in
    rw [hq0]
    cases hd0 : dec (raw 0) with
    | some _ => simp [evalWithAnswerFn_pure]
    | none =>
      have hagTail : ∀ (c : Fin M), inSearchPrefix dec M (fun i => raw i.succ) c.val →
          h (qAt ((start + 1) + c.val)) = raw c.succ := by
        intro c hc
        have hc' : inSearchPrefix dec (M + 1) raw (c.val + 1) := by
          refine ⟨Nat.succ_lt_succ hc.1, fun j hj => ?_⟩
          cases j with
          | zero => exact hd0
          | succ j' => exact hc.2 j' (Nat.lt_of_succ_lt_succ hj)
        have hEq := hag c.succ hc'
        simp only [Fin.val_succ] at hEq
        rwa [show start + (c.val + 1) = (start + 1) + c.val by omega] at hEq
      rw [ih (start + 1) (fun i => raw i.succ) hagTail]
      cases firstSome dec M (fun i => raw i.succ) with
      | none => rfl
      | some p =>
        change some ((start + 1) + p.1, p.2) = some (start + (p.1 + 1), p.2)
        congr 1; exact Prod.ext (by omega) rfl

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
        Function.update (overlaySearchAux dec qAt D M start raw g) q0 y := by
  intro M
  induction M with
  | zero => intro _ _ _ _; rfl
  | succ M ih =>
    intro start raw g hne
    unfold overlaySearchAux; dsimp only
    have hne0 : qAt start ≠ q0.val := by simpa using hne 0
    have hstep :
        (if h : qAt start ∈ D then Function.update (Function.update g q0 y) ⟨qAt start, h⟩ (raw 0)
          else Function.update g q0 y) =
        Function.update (if h : qAt start ∈ D then Function.update g ⟨qAt start, h⟩ (raw 0) else g) q0 y := by
      by_cases hmem : qAt start ∈ D
      · rw [dif_pos hmem, dif_pos hmem]
        exact Function.update_comm (fun he : q0 = ⟨qAt start, hmem⟩ => hne0 (congrArg Subtype.val he).symm) y (raw 0) g
      · rw [dif_neg hmem, dif_neg hmem]
    rw [hstep]
    cases dec (raw 0) with
    | some _ => rfl
    | none =>
      exact ih (start + 1) (fun i => raw i.succ) _ (fun i => by
        have := hne i.succ; simp only [Fin.val_succ] at this
        rwa [show start + (i.val + 1) = (start + 1) + i.val by omega] at this)

theorem overlaySearchAux_apply_of_not_range {β : Type} (dec : BitVec 256 → Option β)
    (qAt : Nat → Query) (D : Finset Query) :
    ∀ (M start : Nat) (raw : Fin M → BitVec 256) (g : D → BitVec 256) (q : D),
      (∀ i : Fin M, q.val ≠ qAt (start + i.val)) →
      overlaySearchAux dec qAt D M start raw g q = g q := by
  intro M
  induction M with
  | zero => intro _ _ _ _ _; rfl
  | succ M ih =>
    intro start raw g q hne
    unfold overlaySearchAux; dsimp only
    have hne0 : q.val ≠ qAt start := by simpa using hne 0
    have hg' : (if h : qAt start ∈ D then Function.update g ⟨qAt start, h⟩ (raw 0) else g) q = g q := by
      by_cases hmem : qAt start ∈ D
      · rw [dif_pos hmem]
        exact Function.update_of_ne (fun he : q = ⟨qAt start, hmem⟩ => hne0 (congrArg Subtype.val he)) (raw 0) g
      · rw [dif_neg hmem]
    cases dec (raw 0) with
    | some _ => exact hg'
    | none =>
      dsimp only
      rw [ih (start + 1) (fun i => raw i.succ) _ q (fun i => by
        have := hne i.succ; simp only [Fin.val_succ] at this
        rwa [show start + (i.val + 1) = (start + 1) + i.val by omega] at this), hg']

theorem overlaySearchAux_apply_eq {β : Type} (dec : BitVec 256 → Option β)
    (qAt : Nat → Query) (D : Finset Query) :
    ∀ (M start : Nat) (raw : Fin M → BitVec 256) (g : D → BitVec 256)
      (_hinj : ∀ i j : Fin M, qAt (start + i.val) = qAt (start + j.val) → i = j)
      (q : D),
      overlaySearchAux dec qAt D M start raw g q =
        letI := Classical.propDecidable
        if h : ∃ c : Fin M, inSearchPrefix dec M raw c.val ∧ q.val = qAt (start + c.val) then
          raw (Classical.choose h)
        else g q := by
  classical
  intro M
  induction M with
  | zero => intro start raw g _ q; simp [overlaySearchAux]
  | succ M ih =>
    intro start raw g hinj q
    unfold overlaySearchAux; dsimp only
    by_cases hq0 : q.val = qAt start
    · have hmem : qAt start ∈ D := hq0 ▸ q.property
      have hqEq : q = ⟨qAt start, hmem⟩ := Subtype.ext hq0
      have hex : ∃ c : Fin (M + 1), inSearchPrefix dec (M + 1) raw c.val ∧ q.val = qAt (start + c.val) :=
        ⟨0, ⟨Nat.zero_lt_succ M, fun _ h => absurd h (Nat.not_lt_zero _)⟩, by simpa using hq0⟩
      have hch0 : Classical.choose hex = 0 :=
        hinj _ 0 (by simpa using (Classical.choose_spec hex).2.symm.trans hq0)
      rw [dif_pos hex, hch0]
      have hstep : (if h : qAt start ∈ D then Function.update g ⟨qAt start, h⟩ (raw 0) else g) q = raw 0 := by
        rw [dif_pos hmem, hqEq, Function.update_self]
      cases dec (raw 0) with
      | some _ => exact hstep
      | none =>
        dsimp only
        rw [overlaySearchAux_apply_of_not_range dec qAt D M (start + 1) (fun i => raw i.succ) _ q (fun i heq => by
          have : qAt (start + 0) = qAt (start + (i.val + 1)) := by rw [Nat.add_zero, ← hq0, heq]; congr 1; omega
          exact Fin.succ_ne_zero i (hinj 0 i.succ this).symm), hstep]
    · have hg' : (if h : qAt start ∈ D then Function.update g ⟨qAt start, h⟩ (raw 0) else g) q = g q := by
        by_cases hmem : qAt start ∈ D
        · rw [dif_pos hmem]
          exact Function.update_of_ne (fun he : q = ⟨qAt start, hmem⟩ => hq0 (congrArg Subtype.val he)) (raw 0) g
        · rw [dif_neg hmem]
      cases hd0 : dec (raw 0) with
      | some _ =>
        dsimp only
        have hnot : ¬ ∃ c : Fin (M + 1), inSearchPrefix dec (M + 1) raw c.val ∧ q.val = qAt (start + c.val) := by
          rintro ⟨c, hcPref, hcEq⟩
          cases c using Fin.cases with
          | zero => exact hq0 (by simpa using hcEq)
          | succ j =>
            have h0 := hcPref.2 0 (Nat.zero_lt_succ j.val)
            rw [show (⟨0, lt_trans (Nat.zero_lt_succ j.val) hcPref.1⟩ : Fin (M + 1)) = 0 from rfl, hd0] at h0
            cases h0
        rw [dif_neg hnot, hg']
      | none =>
        dsimp only
        have hinjTail : ∀ i j : Fin M, qAt ((start + 1) + i.val) = qAt ((start + 1) + j.val) → i = j := by
          intro i j heq
          have heq' : qAt (start + (i.val + 1)) = qAt (start + (j.val + 1)) := by
            simpa only [show start + (i.val + 1) = (start + 1) + i.val by omega,
                        show start + (j.val + 1) = (start + 1) + j.val by omega] using heq
          exact Fin.succ_injective _ (hinj i.succ j.succ heq')
        rw [ih (start + 1) (fun i => raw i.succ) _ hinjTail q, hg']
        have hiff :
            (∃ c : Fin M, inSearchPrefix dec M (fun i => raw i.succ) c.val ∧ q.val = qAt ((start + 1) + c.val)) ↔
            (∃ c : Fin (M + 1), inSearchPrefix dec (M + 1) raw c.val ∧ q.val = qAt (start + c.val)) := by
          constructor
          · rintro ⟨c, hcPref, hcEq⟩
            refine ⟨c.succ, ⟨Nat.succ_lt_succ hcPref.1, fun k hk => ?_⟩, by
              simp only [Fin.val_succ]; rwa [show start + (c.val + 1) = (start + 1) + c.val by omega]⟩
            cases k with
            | zero => exact hd0
            | succ k' => exact hcPref.2 k' (Nat.lt_of_succ_lt_succ hk)
          · rintro ⟨c, hcPref, hcEq⟩
            cases c using Fin.cases with
            | zero => exact absurd (by simpa using hcEq) hq0
            | succ j =>
              simp only [Fin.val_succ] at hcEq
              refine ⟨j, ⟨Nat.lt_of_succ_lt_succ hcPref.1, fun k hk => hcPref.2 (k + 1) (Nat.succ_lt_succ hk)⟩, ?_⟩
              rwa [show (start + 1) + j.val = start + (j.val + 1) by omega]
        by_cases hEx : ∃ c : Fin M, inSearchPrefix dec M (fun i => raw i.succ) c.val ∧ q.val = qAt ((start + 1) + c.val)
        · have hEx' := hiff.mp hEx
          rw [dif_pos hEx, dif_pos hEx']
          have hEqC : (Classical.choose hEx).succ = Classical.choose hEx' := by
            apply hinj; simp only [Fin.val_succ]
            rw [show start + ((Classical.choose hEx).val + 1) = (start + 1) + (Classical.choose hEx).val by omega]
            exact (Classical.choose_spec hEx).2.symm.trans (Classical.choose_spec hEx').2
          rw [← hEqC]
        · rw [dif_neg hEx, dif_neg (mt hiff.mpr hEx)]

theorem overlaySearch_law {α β : Type} (dec : BitVec 256 → Option β) (qAt : Nat → Query)
    (D : Finset Query) :
    ∀ (M start : Nat)
      (_hinj : ∀ i j : Fin M, qAt (start + i.val) = qAt (start + j.val) → i = j)
      (k : (D → BitVec 256) → ProbComp α),
      𝒮[sampleVec M >>= fun raw => tableDraw D >>= fun g =>
        k (overlaySearchAux dec qAt D M start raw g)] =
      𝒮[tableDraw D >>= k] := by
  intro M
  induction M with
  | zero => intro start _ k; simp [sampleVec, overlaySearchAux]
  | succ M ih =>
    intro start hinj k
    simp only [sampleVec, bind_assoc, pure_bind]
    have hinner : ∀ (y : BitVec 256),
        𝒮[sampleVec M >>= fun tail => tableDraw D >>= fun g =>
          k (overlaySearchAux dec qAt D (M + 1) start (Fin.cons y tail) g)] =
        𝒮[tableDraw D >>= fun g =>
          k (if h : qAt start ∈ D then Function.update g ⟨qAt start, h⟩ y else g)] := by
      intro y
      have hcons : ∀ (tail : Fin M → BitVec 256) (g : D → BitVec 256),
          overlaySearchAux dec qAt D (M + 1) start (Fin.cons y tail) g =
          match dec y with
          | some _ => if h : qAt start ∈ D then Function.update g ⟨qAt start, h⟩ y else g
          | none => overlaySearchAux dec qAt D M (start + 1) tail
              (if h : qAt start ∈ D then Function.update g ⟨qAt start, h⟩ y else g) := by
        intro tail g; simp [overlaySearchAux]
      simp_rw [hcons]
      cases dec y with
      | some _ =>
        dsimp only; exact evalSPMF_bind_const_of_probFailure_zero (sampleVec M) (probFailure_sampleVec M) _
      | none =>
        dsimp only
        have hinjTail : ∀ i j : Fin M, qAt ((start + 1) + i.val) = qAt ((start + 1) + j.val) → i = j := by
          intro i j heq
          have heq' : qAt (start + (i.val + 1)) = qAt (start + (j.val + 1)) := by
            simpa only [show start + (i.val + 1) = (start + 1) + i.val by omega,
                        show start + (j.val + 1) = (start + 1) + j.val by omega] using heq
          exact Fin.succ_injective _ (hinj i.succ j.succ heq')
        by_cases hmem : qAt start ∈ D
        · simp only [hmem, ↓reduceDIte]
          have hcomm : ∀ (tail : Fin M → BitVec 256) (g : D → BitVec 256),
              overlaySearchAux dec qAt D M (start + 1) tail (Function.update g ⟨qAt start, hmem⟩ y) =
              Function.update (overlaySearchAux dec qAt D M (start + 1) tail g) ⟨qAt start, hmem⟩ y := by
            intro tail g; apply overlaySearchAux_update_comm
            intro i heq
            have : qAt (start + (i.val + 1)) = qAt (start + 0) := by
              simpa [show start + (i.val + 1) = (start + 1) + i.val by omega] using heq
            exact Fin.succ_ne_zero i (hinj i.succ 0 this)
          simp_rw [hcomm]
          exact ih (start + 1) hinjTail (fun g => k (Function.update g ⟨qAt start, hmem⟩ y))
        · simp only [hmem, ↓reduceDIte]; exact ih (start + 1) hinjTail k
    rw [evalSPMF_bind_congr' ($ᵗ BitVec 256 : ProbComp (BitVec 256)) hinner]
    by_cases hmem : qAt start ∈ D
    · simp only [hmem, ↓reduceDIte]; exact tableDraw_update_absorb D (qAt start) hmem k
    · simp only [hmem, ↓reduceDIte]; exact evalSPMF_bind_const_of_probFailure_zero ($ᵗ BitVec 256) (by simp) _

theorem firstSome_patchAt {β : Type} (dec : BitVec 256 → Option β)
    (reencode : BitVec 256 → β → BitVec 256)
    (hre : ∀ y b b0, dec y = some b0 → dec (reencode y b) = some b) :
    ∀ (M : Nat) (raw : Fin M → BitVec 256) (b : β),
      firstSome dec M (patchAt dec reencode M raw b) =
        (fun p => (p.1, b)) <$> firstSome dec M raw := by
  intro M
  induction M with
  | zero => intro _ _; rfl
  | succ M ih =>
    intro raw b; unfold patchAt firstSome
    cases h0 : dec (raw 0) with
    | some b0 => simp only [Fin.cons_zero, hre (raw 0) b b0 h0]; rfl
    | none =>
      simp only [Fin.cons_zero, Fin.cons_succ, h0]
      rw [ih (fun i => raw i.succ) b]
      cases firstSome dec M (fun i => raw i.succ) <;> rfl

theorem inSearchPrefix_patchAt_iff {β : Type} (dec : BitVec 256 → Option β)
    (reencode : BitVec 256 → β → BitVec 256)
    (hre : ∀ y b b0, dec y = some b0 → dec (reencode y b) = some b)
    (M : Nat) (raw : Fin M → BitVec 256) (b : β) (c : Nat) :
    inSearchPrefix dec M (patchAt dec reencode M raw b) c ↔ inSearchPrefix dec M raw c := by
  have hfs := firstSome_patchAt dec reencode hre M raw b
  cases hf : firstSome dec M raw with
  | none => rw [hf] at hfs; rw [(firstSome_none_spec dec M _ hfs).2, (firstSome_none_spec dec M raw hf).2]
  | some p =>
    rcases p with ⟨c0, b0⟩; rw [hf] at hfs
    obtain ⟨_, _, _, h1⟩ := firstSome_some_spec dec M _ c0 b hfs
    obtain ⟨_, _, _, h2⟩ := firstSome_some_spec dec M raw c0 b0 hf
    rw [h1, h2]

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
    vecPrefix k hk (vecPatch k hk raw p) = p := by
  funext i; simp [vecPrefix, vecPatch, i.isLt]

@[simp] theorem vecPrefix_vecMerge {M : Nat} (k : Nat) (hk : k ≤ M)
    (a : Fin k → BitVec 256) (b : Fin (M - k) → BitVec 256) :
    vecPrefix k hk (vecMerge k hk a b) = a := by
  funext i; simp [vecPrefix, vecMerge, i.isLt]

@[simp] theorem vecPatch_vecMerge {M : Nat} (k : Nat) (hk : k ≤ M)
    (a p : Fin k → BitVec 256) (b : Fin (M - k) → BitVec 256) :
    vecPatch k hk (vecMerge k hk a b) p = vecMerge k hk p b := by
  funext i; dsimp only [vecPatch, vecMerge]; split_ifs <;> rfl

theorem sampleVec_cast {n m : Nat} (h : n = m) :
    𝒮[sampleVec n] = 𝒮[sampleVec m >>= fun b => pure (fun r => b (Fin.cast h r))] := by
  subst h; simp

theorem sampleVec_split_merge : ∀ (k M : Nat) (hk : k ≤ M),
    𝒮[sampleVec k >>= fun a => sampleVec (M - k) >>= fun b => pure (vecMerge k hk a b)] =
      𝒮[sampleVec M] := by
  intro k
  induction k with
  | zero =>
    intro M _; simp only [sampleVec, Nat.sub_zero, pure_bind]
    have hme : ∀ b : Fin M → BitVec 256, vecMerge 0 (Nat.zero_le M) Fin.elim0 b = b := by
      intro b; funext i; simp [vecMerge]
    simp_rw [hme, bind_pure]
  | succ k ih =>
    intro M hk
    cases M with
    | zero => omega
    | succ M' =>
      have hk' : k ≤ M' := by omega
      have hsub : (M' + 1) - (k + 1) = M' - k := by omega
      have hCons : ∀ (y : BitVec 256) (a : Fin k → BitVec 256) (b : Fin (M' - k) → BitVec 256),
          vecMerge (k + 1) hk (Fin.cons y a) (fun r => b (Fin.cast hsub r)) =
            Fin.cons y (vecMerge k hk' a b) := by
        intro y a b; funext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · simp [vecMerge, Fin.cons_zero]
        · simp only [vecMerge, Fin.val_succ, Fin.cons_succ]
          by_cases hj : j.val < k
          · rw [dif_pos (by omega), dif_pos hj]; rfl
          · rw [dif_neg (by omega), dif_neg hj]; exact congrArg b (Fin.ext (by simp))
      have hcast := sampleVec_cast hsub
      simp only [sampleVec, bind_assoc, pure_bind]
      apply evalSPMF_bind_congr' _; intro y
      calc
        𝒮[sampleVec k >>= fun a => sampleVec ((M' + 1) - (k + 1)) >>= fun b =>
            pure (vecMerge (k + 1) hk (Fin.cons y a) b)]
          = 𝒮[sampleVec k >>= fun a => sampleVec (M' - k) >>= fun b =>
              pure (Fin.cons y (vecMerge k hk' a b))] := by
            apply evalSPMF_bind_congr' _; intro a
            rw [evalSPMF_bind_left hcast]; simp only [bind_assoc, pure_bind]
            apply evalSPMF_bind_congr' _; intro b; rw [hCons y a b]
        _ = 𝒮[(sampleVec k >>= fun a => sampleVec (M' - k) >>= fun b =>
              pure (vecMerge k hk' a b)) >>= fun t => pure (Fin.cons y t)] := by
            simp only [bind_assoc, pure_bind]
        _ = 𝒮[sampleVec M' >>= fun tail => pure (Fin.cons y tail)] :=
            evalSPMF_bind_left (ih M' hk') _

theorem sampleVec_prefix_map {α : Type} {M : Nat} (k : Nat) (hk : k ≤ M)
    (f : (Fin k → BitVec 256) → ProbComp α) :
    𝒮[sampleVec M >>= fun raw => f (vecPrefix k hk raw)] = 𝒮[sampleVec k >>= f] := by
  rw [← evalSPMF_bind_left (sampleVec_split_merge k M hk)]
  simp only [bind_assoc, pure_bind, vecPrefix_vecMerge]
  apply evalSPMF_bind_congr' _; intro a
  exact evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleVec _) _

def patchWotsPrefix (w : WotsLeaf) (mWots : Nat) (raw : Fin mWots → BitVec 256)
    (tgt : ValidWots w.l.val) : Fin mWots → BitVec 256 :=
  vecPatch (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw
    (patchAt (decodeValidWots w.l.val) (reencodeWots w.l.val) (htSearchCap mWots w.l.val)
      (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw) tgt)

theorem patchWotsPrefix_law (w : WotsLeaf) (mWots : Nat) :
    𝒮[sampleVec mWots >>= fun raw => sampleValidWots w.l.val >>= fun v =>
      pure (patchWotsPrefix w mWots raw v)] =
    𝒮[sampleVec mWots] := by
  let k := htSearchCap mWots w.l.val
  have hk : k ≤ mWots := htSearchCap_le mWots w.l.val
  rw [← evalSPMF_bind_left (sampleVec_split_merge k mWots hk)]
  simp only [bind_assoc, pure_bind]
  have hswap : ∀ (a : Fin k → BitVec 256),
      𝒮[sampleVec (mWots - k) >>= fun b => sampleValidWots w.l.val >>= fun v =>
        pure (patchWotsPrefix w mWots (vecMerge k hk a b) v)] =
      𝒮[sampleValidWots w.l.val >>= fun v => sampleVec (mWots - k) >>= fun b =>
        pure (vecMerge k hk (patchAt (decodeValidWots w.l.val) (reencodeWots w.l.val) k a v) b)] := by
    intro a; rw [evalSPMF_bind_bind_swap]
    apply evalSPMF_bind_congr' _; intro v
    apply evalSPMF_bind_congr' _; intro b
    simp only [patchWotsPrefix, k, vecPrefix_vecMerge, vecPatch_vecMerge]
  have hStep :
      𝒮[sampleVec k >>= fun a => sampleVec (mWots - k) >>= fun b =>
          sampleValidWots w.l.val >>= fun v =>
            pure (patchWotsPrefix w mWots (vecMerge k hk a b) v)] =
      𝒮[sampleVec k >>= fun a => sampleValidWots w.l.val >>= fun v =>
          sampleVec (mWots - k) >>= fun b =>
            pure (vecMerge k hk (patchAt (decodeValidWots w.l.val) (reencodeWots w.l.val) k a v) b)] := by
    apply evalSPMF_bind_congr' _; intro a; exact hswap a
  rw [hStep]
  have hOuter :
      𝒮[sampleVec k >>= fun a => sampleValidWots w.l.val >>= fun v =>
        sampleVec (mWots - k) >>= fun b =>
          pure (vecMerge k hk (patchAt (decodeValidWots w.l.val) (reencodeWots w.l.val) k a v) b)] =
      𝒮[(sampleVec k >>= fun a => sampleValidWots w.l.val >>= fun v =>
          pure (patchAt (decodeValidWots w.l.val) (reencodeWots w.l.val) k a v)) >>= fun p =>
        sampleVec (mWots - k) >>= fun b => pure (vecMerge k hk p b)] := by
    simp only [bind_assoc, pure_bind]
  rw [hOuter, evalSPMF_bind_left (patchWots_law w.l.val k), sampleVec_split_merge k mWots hk]

end ShrincsGolfCandidate.M167_2832.SecPatch
